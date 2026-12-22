import Weighted
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Conjecture 9, KPPSS, arXiv:1010.5167, p. 21.
Specialize the rational witness and its proof to Mathlib's complex numbers. -/

namespace Weighted

def cm : Modulus ℂ where
  B z n := ‖z‖ ≤ (n : ℝ)
  integer := by
    intro x n
    change ‖(x : ℂ)‖ ≤ (n : ℝ) ↔ x.natAbs ≤ n
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show |x| ≤ (n : ℤ) ↔ x.natAbs ≤ n by rw [← Int.natCast_natAbs]; omega)
  triangle := by
    intro x y m n hx hy
    change ‖x + y‖ ≤ ((m + n : ℕ) : ℝ)
    rw [Nat.cast_add]
    exact (norm_add_le x y).trans (add_le_add hx hy)
  product := by
    intro x y m n hx hy
    change ‖x * y‖ ≤ ((m * n : ℕ) : ℝ)
    rw [Nat.cast_mul, norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) (Nat.cast_nonneg _)
  inverse := by
    intro x n h
    change ¬ ‖(n : ℂ) * x‖ ≤ ((1 : ℕ) : ℝ) at h
    rw [Nat.cast_one, norm_mul, Complex.norm_natCast, not_le] at h
    change ‖x⁻¹‖ ≤ (n : ℝ)
    rw [norm_inv]
    have hx : 0 < ‖x‖ := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hn))
        (lt_trans zero_lt_one h)
    exact (inv_le_iff_one_le_mul₀ hx).mpr h.le

theorem ce : Euclidean cm Complex.I where
  gaussian := by
    intro x y n
    change ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ (n : ℝ) ↔ _
    rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg n), Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, sub_zero, zero_add, add_zero, mul_one]
    rw [← sq, ← sq]
    norm_cast
  cancel := by
    intro x d n hd h
    change ‖(d : ℂ) * x‖ ≤ ((d*n : ℕ) : ℝ) at h
    rw [norm_mul, Complex.norm_natCast, Nat.cast_mul] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast hd : 0 < (d : ℝ))

noncomputable def unpack (a : Atom) : ℂ × ℝ :=
  (point Complex.I a, (a.w : ℝ) / 500000)

theorem cauchy_eq (z : ℂ) (l : List Atom) :
    ((l.map unpack).map (fun p => (p.2 : ℂ) / (z - p.1))).sum =
    cauchy Complex.I z l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, cauchy]
    change ((↑((a.w : ℝ) / 500000) : ℂ) / (z - point Complex.I a)) + _ =
      ((a.w : ℂ) * 500000⁻¹) * (z - point Complex.I a)⁻¹ + _
    push_cast
    simp only [div_eq_mul_inv]

end Weighted
