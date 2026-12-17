import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Algebra of the transverse Taylor coefficients for two voltage gradients.

The parameter t translates the diagonal entries of the grounded matrix
by -t. The entries of the first quadratic form are constant. The second
form is allowed to vary. We eliminate both forms and the entire symmetric
variation of the grounded matrix, in arbitrary finite dimension.
-/

namespace VoltageRank

open Filter Set

/-- The spectrum in the two normal blocks has no cubic resonance. -/
theorem noCubicResonance (a b c lo hi : ℝ)
    (ha : lo ≤ |a| ∧ |a| ≤ hi)
    (hb : lo ≤ |b| ∧ |b| ≤ hi)
    (hc : lo ≤ |c| ∧ |c| ≤ hi)
    (gap : hi < 2 * lo) : a + b + c ≠ 0 := by
  intro h
  rcases le_total 0 a with ap | an <;>
    rcases le_total 0 b with bp | bn <;>
    rcases le_total 0 c with cp | cn <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] at ha hb hc <;> linarith

/-- At a fixed translation the two transposed off-diagonal equations agree. -/
theorem offEntry (s u t p q d : ℝ) (hs : s ≠ u)
    (h : (s-t)*p + (u-t)*q = d)
    (k : (u-t)*p + (s-t)*q = d) :
    q = p ∧ (s+u-2*t)*p = d := by
  have w : (s-u)*(q-p) = 0 := by linear_combination k - h
  have he := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr hs))
  subst q
  exact ⟨rfl, by linear_combination h⟩

/-- Differentiate the diagonal constraint and combine it with the
quadratic transport equation after clearing denominators. -/
theorem diagonalAt (s t p d v : ℝ) (q : ℝ → ℝ)
    (hd : HasDerivAt q v t)
    (eqn : ∀ᶠ x in nhds t, (s-x)*(p+q x) = d)
    (transport : (s-t)^2*v + 4*(s-t)*q t - 2*d = 0) :
    4*(s-t)*p = 3*d := by
  have hc := ((hasDerivAt_const t s).sub (hasDerivAt_id' t)).mul
    ((hasDerivAt_const t p).add hd)
  have hz := hc.unique ((hasDerivAt_const t d).congr_of_eventuallyEq eqn)
  change (0 - 1) * (p + q t) + (s - t) * (0 + v) = 0 at hz
  have he : (s-t)*(p+q t) = d := eqn.self_of_nhds
  linear_combination 5 * he - transport + (s-t) * hz

/-- The scalar elimination applies separately to each matrix entry.
The last hypothesis is needed only on the diagonal. -/
theorem eliminate (s u p d : ℝ) (q : ℝ → ℝ) (I : Set ℝ)
    (op : IsOpen I) (t r : ℝ) (ht : t ∈ I) (hr : r ∈ I) (hne : t ≠ r)
    (pos : ∀ x ∈ I, 0 < u-x)
    (eqn : ∀ x ∈ I, (s-x)*p + (u-x)*q x = d)
    (symm : ∀ x ∈ I, (u-x)*p + (s-x)*q x = d)
    (flow : s = u → ∀ x ∈ I, ∃ v, HasDerivAt q v x ∧
      (s-x)^2*v + 4*(s-x)*q x - 2*d = 0) :
    d = 0 ∧ p = 0 ∧ ∀ x ∈ I, q x = 0 := by
  have hp : p = 0 := by
    by_cases he : s = u
    · subst u
      have law (x : ℝ) (hx : x ∈ I) : 4*(s-x)*p = 3*d := by
        obtain ⟨v,hv,htv⟩ := flow rfl x hx
        apply diagonalAt s x p d v q hv _ htv
        filter_upwards [op.mem_nhds hx] with y hy
        rw [mul_add]
        exact eqn y hy
      have h : (t-r)*p = 0 := by linear_combination (law r hr - law t ht) / 4
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    · have law (x : ℝ) (hx : x ∈ I) :=
        (offEntry s u x p (q x) d he (eqn x hx) (symm x hx)).2
      have h : (t-r)*p = 0 := by linear_combination (law r hr - law t ht) / 2
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hd : d = 0 := by
    by_cases he : s = u
    · subst u
      obtain ⟨v,hv,htv⟩ := flow rfl t ht
      have h := diagonalAt s t p d v q hv (by
        filter_upwards [op.mem_nhds ht] with y hy
        rw [mul_add]
        exact eqn y hy) htv
      rw [hp, mul_zero] at h
      linarith
    · have h := (offEntry s u t p (q t) d he (eqn t ht) (symm t ht)).2
      rw [hp, mul_zero] at h
      exact h.symm
  refine ⟨hd,hp,?_⟩
  intro x hx
  have h := eqn x hx
  rw [hp, mul_zero, zero_add, hd] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (pos x hx))

/-- The sum, the third coordinate and the voltage coordinate determine a triple. -/
theorem recoverTriple (a b c : ℝ) (mass : a+b+c = 0)
    (voltage : 2*a-3*b+c = 0) (third : c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  exact ⟨by linarith, by linarith, third⟩

/-- A symmetric variation D and two symmetric quadratic forms P and Q
which satisfy the coefficient identities along an open translation
interval must vanish. Only the diagonal part of the transport law for
Q is required. P is written using its constant value on the interval. -/
theorem vanishForms {ι : Type*} (s : ι → ℝ) (inj : Function.Injective s)
    (D P : ι → ι → ℝ) (Q : ι → ι → ℝ → ℝ)
    (dSym : ∀ i j, D i j = D j i) (pSym : ∀ i j, P i j = P j i)
    (qSym : ∀ i j, Q i j = Q j i)
    (I : Set ℝ) (op : IsOpen I) (t r : ℝ) (ht : t ∈ I) (hr : r ∈ I) (hne : t ≠ r)
    (pos : ∀ i, ∀ x ∈ I, 0 < s i - x)
    (eqn : ∀ i j, ∀ x ∈ I,
      (s i - x)*P i j + (s j - x)*Q i j x = D i j)
    (flow : ∀ i, ∀ x ∈ I, ∃ v, HasDerivAt (Q i i) v x ∧
      (s i - x)^2*v + 4*(s i - x)*Q i i x - 2*D i i = 0) :
    D = 0 ∧ P = 0 ∧ ∀ i j, ∀ x ∈ I, Q i j x = 0 := by
  have entry (i j : ι) : D i j = 0 ∧ P i j = 0 ∧ ∀ x ∈ I, Q i j x = 0 := by
    apply eliminate (s i) (s j) (P i j) (D i j) (Q i j) I op t r ht hr hne
      (pos j) (eqn i j)
    · rw [pSym i j, qSym i j, dSym i j]
      exact eqn j i
    · intro h
      have hij := inj h
      subst j
      exact flow i
  exact ⟨funext fun i => funext fun j => (entry i j).1,
    funext fun i => funext fun j => (entry i j).2.1,
    fun i j => (entry i j).2.2⟩

/-- A diagonal operator with nonzero distinct eigenvalues is cyclic
on a vector having no zero component. This dual version starts with
the first power, so no value of the original vector is needed.
Multiplying the moments by a linear factor removes a coordinate. -/
theorem positivePowers {ι : Type*} (s : ι → ℝ) (inj : Function.Injective s)
    (nz : ∀ i, s i ≠ 0) (S : Finset ι) (b : ι → ℝ)
    (mom : ∀ k : ℕ, k < S.card → ∑ i ∈ S, b i * s i ^ (k+1) = 0) :
    ∀ i ∈ S, b i = 0 := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Finset.sum_insert ha] at mom
    have red (k : ℕ) (hk : k < S.card) :
        ∑ i ∈ S, (b i * (s i - s a)) * s i ^ (k+1) = 0 := by
      calc
        _ = ∑ i ∈ S, (b i * s i ^ (k+1+1) - s a * (b i * s i ^ (k+1))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ (s i) (k+1)]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h := mom (k+1) (Nat.succ_lt_succ hk)
          rw [pow_succ (s a) (k+1)] at h
          linear_combination h - s a * mom k (Nat.lt_succ_of_lt hk)
    have core (i : ι) (hi : i ∈ S) : b i = 0 := by
      have h := ih (fun j => b j * (s j - s a)) red i hi
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr
        (fun eq => ha (inj eq ▸ hi)))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · have h0 := mom 0 (Nat.succ_pos _)
      rw [Finset.sum_eq_zero (fun j hj => by rw [core j hj, zero_mul]), add_zero,
        pow_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right (nz _)
    · exact core i h

#print axioms positivePowers
#print axioms vanishForms
#print axioms noCubicResonance
#print axioms offEntry
#print axioms diagonalAt
#print axioms eliminate
#print axioms recoverTriple

end VoltageRank
