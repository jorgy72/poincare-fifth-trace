import TwistRatios
/-! Arithmetic inverse theorem of Note 41. Input: the state and fifth
trace formulas, treated as functions of a row and its positive parameter.
The code allows even parameter pairs excluded by the free-action
classification. The torus action itself is not formalized here. -/
namespace Sphere.Twist
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

inductive Shape where
  | C | D (n : ℕ) | T | O | I
  deriving DecidableEq, Repr
open Shape

def good : Shape → Prop
  | D n => 2 ≤ n
  | _ => True

def a (n : ℕ) : ℕ := if 2 ∣ n then 6 else 3
def x (n : ℕ) : ℕ := if 5 ∣ n then 5*n else n
def d (n : ℕ) : ℕ := if 5 ∣ n then 175 else 7

def base : Shape → ℕ
  | C => 1
  | D n => 2*(n^2+7)
  | T => 42
  | O => 56
  | I => 74

def five (m : ℕ) : ℕ := if 5 ∣ m then 5 else 1

def factor : Shape → ℕ → ℕ
  | C, m => five m
  | D n, m => if 5 ∣ n then 5*n+a n else (n+a n)*five m
  | T, m => 8*five m
  | O, m => 10*five m
  | I, _ => 30

def states (S : Shape) (m : ℕ) := base S * m^2
def trace5 (S : Shape) (m : ℕ) := factor S m * m
def score : Shape → ℚ
  | C => 1
  | T => 21/32
  | O => 14/25
  | I => 37/18
  | D n => (2:ℚ)*((x n:ℚ)^2 + (d n:ℚ))/((x n:ℚ)+a n)^2

theorem inputs {n : ℕ} (hn : 2 ≤ n) :
    (a n,d n) ∈ specs ∧ allowed (a n,d n) (x n+a n) = true := by
  simp [allowed,specs,a,d,x]
  split_ifs <;> simp <;> omega

theorem adim (n : ℕ) : 3 ≤ a n ∧ a n ≤ 6 := by unfold a;split <;> omega

theorem dihedralScore {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : score (D n) = score (D m)) : n = m := by
  have an := (adim n).1
  have am := (adim m).1
  have dn : 0 < (a n:ℚ) := by exact_mod_cast (show 0 < a n by omega)
  have dm : 0 < (a m:ℚ) := by exact_mod_cast (show 0 < a m by omega)
  simp only [score] at h
  have t := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have t' : ((x n:ℚ)^2+d n)*((x m:ℚ)+a m)^2 =
      ((x m:ℚ)^2+d m)*((x n:ℚ)+a n)^2 := by linarith only [t]
  have q : ((x n)^2+d n)*(x m+a m)^2 =
           ((x m)^2+d m)*(x n+a n)^2 := by exact_mod_cast t'
  obtain ⟨e,f⟩ := dihedral (inputs hn).1 (inputs hm).1 _ _ (inputs hn).2 (inputs hm).2 q
  simp only [Prod.mk.injEq,d] at e
  unfold x at f
  split_ifs at * <;> omega

def avoids (u : ℚ) : Prop := 1/4 < u ∧ u < 37/18 ∧ u ≠ 1 ∧ u ≠ 21/32 ∧ u ≠ 14/25

theorem away {n : ℕ} (hn : 2 ≤ n) : avoids (score (D n)) := by
  by_cases h : n < 14
  · interval_cases n <;> norm_num [avoids,score,a,d,x]
  have aux : 14 ≤ x n := by unfold x;split <;> omega
  have val : (14:ℚ) ≤ x n := by exact_mod_cast aux
  have a1 : (3:ℚ) ≤ a n := by exact_mod_cast (adim n).1
  have a2 : (a n:ℚ) ≤ 6 := by exact_mod_cast (adim n).2
  have hp : 0 < ((x n:ℚ)+a n)^2 := by positivity
  have diff : (x n:ℚ)^2 +222*x n+333 > 36*d n := by
    have h14 : (14:ℚ) ≤ n := by exact_mod_cast (show 14 ≤ n by omega)
    unfold d x
    split <;> push_cast <;> nlinarith
  have hlo : 1 < score (D n) := by
    rw [score, lt_div_iff₀ hp]
    have c : ((x n:ℚ)+a n)^2 ≤ ((x n:ℚ)+6)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have d7 : (7:ℚ) ≤ d n := by unfold d;split <;> norm_num
    nlinarith
  have hhi : score (D n) < 37/18 := by
    rw [score, div_lt_iff₀ hp]
    have c : ((x n:ℚ)+3)^2 ≤ ((x n:ℚ)+a n)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith
  unfold avoids
  exact ⟨by linarith,hhi,by linarith,by linarith,by linarith⟩


theorem inject {A B : Shape} (ha : good A) (hb : good B)
    (he : score A = score B) : A = B := by
  cases A <;> cases B <;> simp only [good] at ha hb
  all_goals try rfl
  all_goals try exact congrArg D (dihedralScore ha hb he)
  all_goals try
    obtain ⟨_,hi,c,t,o⟩ := away ha
    simp only [score] at he hi c t o
    exfalso; first | exact c he | exact t he | exact o he | exact hi.ne he
  all_goals try
    obtain ⟨_,hi,c,t,o⟩ := away hb
    simp only [score] at he hi c t o
    exfalso; first | exact c he.symm | exact t he.symm | exact o he.symm | exact hi.ne he.symm
  all_goals norm_num [score] at he

theorem bounded {A : Shape} (ha : good A) :
    1/4 < score A ∧ score A < 3 := by
  cases A <;> try norm_num [score]
  rename_i n
  have u := away (n:=n) ha
  have v := u.2.1
  rw [score] at v
  exact ⟨u.1,by linarith only [v]⟩

def read (M F : ℕ) : ℚ := (M:ℚ)/(F:ℚ)^2

theorem scales {A : Shape} (m : ℕ) (hm : 0 < m) :
    read (states A m) (trace5 A m) = score A ∨
    read (states A m) (trace5 A m)*25 = score A := by
  have mm : 0 < (m:ℚ) := by exact_mod_cast hm
  cases A
  case D n =>
    have ap : 0 < (a n:ℚ) := by exact_mod_cast (show 0 < a n by have := adim n;omega)
    simp only [read,states,trace5,base,score,factor,x,d,five]
    split_ifs <;> push_cast
    all_goals first | (left;field_simp; ring1) | (right;field_simp; ring1)
  all_goals
    simp only [read,states,trace5,base,score,factor,five]
    try split_ifs
    all_goals push_cast
    all_goals first | (left;field_simp <;> ring1) | (right;field_simp; ring1)

def decodeScore (M F : ℕ) :=
   if read M F < 1/8 then read M F * 25 else read M F

theorem decoded {A : Shape} {m : ℕ} (ha : good A) (hm : 0 < m) :
    decodeScore (states A m) (trace5 A m) = score A := by
  have ⟨u,v⟩ := bounded ha
  unfold decodeScore
  rcases scales (A:=A) m hm with h|h <;> split <;> linarith

/-- Formula-level decoder on all five rows. The only restrictions are
    positive scale (cyclic order or multiplier) and n ≥ 2. -/
theorem fifth_trace {A B : Shape} {m k : ℕ} (ha : good A) (hb : good B)
    (hm : 0 < m) (hk : 0 < k)
    (hM : states A m = states B k)
    (hT : trace5 A m = trace5 B k) :
    A = B ∧ m = k := by
  have h : score A = score B := by
    rw [← decoded ha hm,← decoded hb hk,hM,hT]
  have e := inject ha hb h
  subst B
  have u : 0 < base A := by cases A <;> simp [base]
  have w : m^2 = k^2 := Nat.eq_of_mul_eq_mul_left u hM
  exact ⟨rfl,by nlinarith⟩

theorem sharp_five :
    states C 16 = states (D 5) 2 ∧ trace5 C 16 = 16 ∧
    trace5 (D 5) 2 = 56 ∧ states I 1 = 74 ∧ trace5 I 1 = 30 := by
  decide +kernel

end Sphere.Twist
