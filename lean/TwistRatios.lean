import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Note 41. The infinite dihedral comparison. An exceptional
denominator (5 n + a) always has 25 dividing 5 n. Only this
congruence and n ≥ 2 are needed, even with all four types mixed. -/

namespace Sphere.Twist

abbrev Data := ℕ × ℕ
def specs : List Data := [(3,7),(6,7),(3,175),(6,175)]
def c (A : Data) := A.1^2+A.2
def allowed (A : Data) (X : ℕ) : Bool :=
  decide (A.1+2 ≤ X ∧ (A.2 = 175 → 25 ∣ X-A.1))

def divisors (n : ℕ) := (List.range (n+1)).filter fun r => decide (r ∣ n)

def num (A B : Data) (r s : ℕ) : ℤ :=
  (c A:ℤ) * s^2 - (c B:ℤ) * r^2
def den (A B : Data) (r s : ℕ) : ℤ :=
  2 * r * (s:ℤ) * ((A.1:ℤ)*s - (B.1:ℤ)*r)

def test (A B : Data) (r s : ℕ) : Bool :=
  let n := num A B r s
  let d := den A B r s
  let t := (n/d).toNat
  decide (Nat.Coprime r s → (A = B ∧ r = s) ∨
    (d = 0 ∧ n ≠ 0) ∨
    (d ≠ 0 ∧ ¬(n = d*t ∧ allowed A (r*t) = true ∧ allowed B (s*t) = true)))

theorem finiteCertificate :
    (specs.all fun A => specs.all fun B =>
      (divisors (c A)).all fun r => (divisors (c B)).all fun s =>
       test A B r s) = true := by decide +kernel

theorem dvd_list {A : Data} (h : A ∈ specs) {r : ℕ} (hr : r ∣ c A) :
    r ∈ divisors (c A) := by
  have p : 0 < c A := by
    simp [specs] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have hx := Nat.le_of_dvd p hr
  simp [divisors,hr, Nat.lt_succ_of_le hx]

theorem finish {A B : Data} {r s t : ℕ}
    (ha : A ∈ specs) (hb : B ∈ specs) (hr : r ∣ c A) (hs : s ∣ c B)
    (cop : Nat.Coprime r s) (e : num A B r s = den A B r s*t)
    (a : allowed A (r*t) = true) (b : allowed B (s*t) = true) :
    A=B ∧ r=s := by
  have e1 := List.all_eq_true.mp finiteCertificate A ha
  have e2 := List.all_eq_true.mp e1 B hb
  have e3 := List.all_eq_true.mp e2 r (dvd_list ha hr)
  have e4 := List.all_eq_true.mp e3 s (dvd_list hb hs)
  simp only [test,decide_eq_true_eq] at e4
  rcases e4 cop with h | ⟨hd,hn⟩ | ⟨hd,hn⟩
  · exact h
  · rw [hd,zero_mul] at e
    exact (hn e).elim
  · have q := Int.ediv_eq_of_eq_mul_right hd e
    rw [q,Int.toNat_natCast] at hn
    exact (hn ⟨e,a,b⟩).elim

theorem dihedral {A B : Data} (ha : A ∈ specs) (hb : B ∈ specs)
    (x y : ℕ) (hx : allowed A (x+A.1) = true) (hy : allowed B (y+B.1) = true)
    (eq : (x^2+A.2)*(y+B.1)^2 = (y^2+B.2)*(x+A.1)^2) :
    A=B ∧ x=y := by
  obtain ⟨r,s,cop,er,es⟩ := Nat.exists_coprime (x+A.1) (y+B.1)
  let t := Nat.gcd (x+A.1) (y+B.1)
  change x+A.1 = r*t at er
  change y+B.1 = s*t at es
  have tpos : 0 < t := Nat.gcd_pos_of_pos_left _ (by
    simp only [allowed,decide_eq_true_eq] at hx;omega)
  rw [er] at hx
  rw [es] at hy
  have E : c A*s^2 + 2*B.1*r^2*s*t = c B*r^2 + 2*A.1*s^2*r*t := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<t^2 by positivity)
    have A1 : c A + (x+A.1)^2 = (x^2+A.2)+ 2*A.1*(x+A.1) := by unfold c;ring
    have B1 : c B + (y+B.1)^2 = (y^2+B.2)+ 2*B.1*(y+B.1) := by unfold c;ring
    rw [er,es] at eq
    rw [er] at A1
    rw [es] at B1
    linear_combination (s*t)^2*A1 - (r*t)^2*B1 + eq
  have dv (a b c : ℕ) (h : a ∣ c) (k : a ∣ b+c) : a ∣ b :=
    (Nat.dvd_add_iff_left h).mpr k
  have hr : r ∣ c A := by
    apply (cop.pow_right 2).dvd_of_dvd_mul_right
    apply dv _ _ (2*B.1*r^2*s*t)
    · exact ⟨2*B.1*r*s*t, by ring⟩
    · rw [E]
      exact ⟨c B*r + 2*A.1*s^2*t, by ring⟩
  have hs : s ∣ c B := by
    apply (cop.symm.pow_right 2).dvd_of_dvd_mul_right
    apply dv _ _ (2*A.1*s^2*r*t)
    · exact ⟨2*A.1*s*r*t, by ring⟩
    · rw [← E]
      exact ⟨c A*s + 2*B.1*r^2*t, by ring⟩
  have h : num A B r s = den A B r s * t := by
    unfold num den
    have z : (c A:ℤ)*s^2+2*(B.1:ℤ)*r^2*s*t =
        (c B:ℤ)*r^2+2*(A.1:ℤ)*s^2*r*t := by exact_mod_cast E
    linear_combination z
  obtain ⟨h1,h2⟩ := finish ha hb hr hs cop h hx hy
  subst B;subst s
  exact ⟨rfl,by omega⟩

end Sphere.Twist
