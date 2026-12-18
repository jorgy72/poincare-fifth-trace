import TwistDecoder
/-! Formula-level classification of the ambiguities left by the state
count and trace at power 1. All pairs of different shapes are treated,
even without the coprimality restrictions on real spherical groups. -/
namespace Sphere.Twist
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Shape

def f1 : Shape → ℕ
 | C => 1
 | D n => n+a n
 | T => 8
 | O => 10
 | I => 10

def trace1 (A : Shape) (m : ℕ) : ℕ := f1 A * m

def firstScore (A : Shape) := (base A : ℚ) / (f1 A : ℚ)^2

theorem d1 {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (h : firstScore (D n) = firstScore (D k)) : n = k := by
  have pn : 0 < (a n:ℚ) := by exact_mod_cast (show 0 < a n by have := adim n;omega)
  have pk : 0 < (a k:ℚ) := by exact_mod_cast (show 0 < a k by have := adim k;omega)
  simp only [firstScore,base,f1] at h
  push_cast at h
  have e := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have b : ((n:ℚ)^2+7)*((k:ℚ)+a k)^2 = ((k:ℚ)^2+7)*((n:ℚ)+a n)^2 := by
    linarith only [e]
  have hs (j : ℕ) : (a j,7) ∈ specs := by
    unfold a; split <;> decide
  have hv (j : ℕ) (hj : 2 ≤ j) : allowed (a j,7) (j+a j) = true := by
    simp [allowed,hj,add_comm]
  exact (dihedral (hs n) (hs k) n k (hv n hn) (hv k hk) (by exact_mod_cast b)).2

def special (q : ℚ) := q ≠ firstScore T ∧ q ≠ firstScore O ∧ q ≠ firstScore I

theorem separate {n : ℕ} (hn : 2 ≤ n) : special (firstScore (D n)) := by
  by_cases h : n < 14
  · interval_cases n <;> norm_num [special,firstScore,base,f1,a]
  have lo : (14:ℚ) ≤ n := by exact_mod_cast (show 14 ≤ n by omega)
  have hi : (a n:ℚ) ≤ 6 := by exact_mod_cast (adim n).2
  have hbig : 1 < firstScore (D n) := by
    simp only [firstScore,base,f1]
    push_cast
    rw [lt_div_iff₀ (by positivity)]
    have c : ((n:ℚ)+a n)^2 ≤ ((n:ℚ)+6)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith
  unfold special
  have e : firstScore T < 1 ∧ firstScore O < 1 ∧ firstScore I < 1 := by
    norm_num [firstScore,base,f1]
  exact ⟨(e.1.trans hbig).ne',(e.2.1.trans hbig).ne',(e.2.2.trans hbig).ne'⟩

theorem first_shapes {A B : Shape} (ha : good A) (hb : good B)
    (he : firstScore A = firstScore B) :
    A = B ∨ (A=C ∧ B=D 5) ∨ (A=D 5 ∧ B=C) := by
  have w : firstScore (D 5) = firstScore C := by norm_num [firstScore,base,f1,a]
  cases A <;> cases B <;> simp only [good] at ha hb
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inl (congrArg D (d1 ha hb he))
  all_goals try exact Or.inr (Or.inl ⟨rfl,congrArg D (d1 hb (by decide) (he.symm.trans w.symm))⟩)
  all_goals try exact Or.inr (Or.inr ⟨congrArg D (d1 ha (by decide) (he.trans w.symm)),rfl⟩)
  all_goals try
    obtain ⟨t,o,i⟩ := separate ha
    exfalso; first | exact t he | exact o he | exact i he
  all_goals try
    obtain ⟨t,o,i⟩ := separate hb
    exfalso; first | exact t he.symm | exact o he.symm | exact i he.symm
  all_goals norm_num [firstScore,base,f1] at he

theorem scaled1 (A : Shape) (m : ℕ) (hm : 0 < m) :
    read (states A m) (trace1 A m) = firstScore A := by
  have mm : 0 < (m:ℚ) := by exact_mod_cast hm
  have ff : 0 < (f1 A:ℚ) := by
    have w : 0 < f1 A := by
      cases A <;> simp [f1,a]
      split <;> omega
    exact_mod_cast w
  simp only [read,states,trace1,firstScore]
  push_cast
  field_simp
  ring

theorem first_fibers {A B : Shape} {m k : ℕ} (ha : good A) (hb : good B)
    (hm : 0 < m) (hk : 0 < k) :
    (states A m = states B k ∧ trace1 A m = trace1 B k) ↔
    (A=B ∧ m=k) ∨ (A=C ∧ B=D 5 ∧ m=8*k) ∨ (A=D 5 ∧ B=C ∧ k=8*m) := by
  constructor
  · rintro ⟨u,v⟩
    have e : firstScore A = firstScore B := by
      rw [← scaled1 A m hm, ← scaled1 B k hk,u,v]
    rcases first_shapes ha hb e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h : 0 < base A := by cases A <;> simp [base]
      have t : m^2=k^2 := Nat.eq_of_mul_eq_mul_left h u
      exact Or.inl ⟨rfl,by nlinarith⟩
    · right;left
      norm_num [trace1,f1,a] at v
      exact ⟨rfl,rfl,v⟩
    · right;right
      norm_num [trace1,f1,a] at v
      exact ⟨rfl,rfl,v.symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    all_goals (norm_num [states,base,trace1,f1,a];ring)

def cyclicFlag : Shape → Bool
 | C => true
 | _ => false

theorem one_bit {A B : Shape} {m k : ℕ} (ha : good A) (hb : good B)
    (hm : 0 < m) (hk : 0 < k) (hM : states A m = states B k)
    (hT : trace1 A m = trace1 B k) (hC : cyclicFlag A = cyclicFlag B) :
    A=B ∧ m=k := by
  rcases (first_fibers ha hb hm hk).mp ⟨hM,hT⟩ with e|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact e
  · contradiction
  · contradiction

/-- Equality table for the two exceptional rows, after canceling
    the common m*gcd(2m,q). Here k=v₂(m), b=v₂(q), and h means 5|q. -/
def cRow (k b : ℕ) : ℕ := if b ≤ k+1 then 8 else if b = k+2 then 16 else 32
def dRow (k b : ℕ) (h : Bool) : ℕ :=
    (if h then 28 else 8) + (if b ≤ k+1 then 0 else 4)

theorem compare_pair (k b : ℕ) (h : Bool) :
    cRow k b = dRow k b h ↔
      (h = false ∧ b ≤ k+1) ∨ (h = true ∧ k+3 ≤ b) := by
  cases h <;> simp [cRow,dRow] <;> split_ifs <;> omega

end Sphere.Twist
