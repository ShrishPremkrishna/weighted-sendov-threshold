import WeightedComplex
import Mathlib.Tactic.Ring

/-!
Nine rational atoms refute the finite weighted Sendov conjecture.
We evaluate coefficient lists at u = z⁻¹, so the leading coefficient
of the usual numerator comes first. A Schur step at |u| ≥ 1 reduces
the length by one. Only a difference of squared norms is needed.
-/

namespace Weighted.Nine
open Complex
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def site (x y : ℤ) (w : ℕ) : Atom := ⟨x,y,w⟩

def sites := [
  site 0 0 54698,
  site 2264725535 6598196582 58530,
  site 8359058994 9852250963 54707,
  site 14942594253 8561396824 54707,
  site 19193145028 3364979312 54707,
  site 2264725535 (-6598196582) 58530,
  site 8359058994 (-9852250963) 54707,
  site 14942594253 (-8561396824) 54707,
  site 19193145028 (-3364979312) 54707]

def poly := (build sites).2

def mix (a b : ℤ) (p q : Poly) :=
  plus (scale (a,0) p) (scale (-b,0) q)

def common (p : Poly) : ℕ := p.foldl (fun d c => Nat.gcd d c.1.natAbs) 0

def reduceRow (p : Poly) : ℕ × Poly :=
  let d := common p
  (d,p.map fun c => (c.1 / d, 0))

/-- Every equality, even the cancellation of common factors, is rechecked. -/
def check : ℕ → Poly → Bool
  | 0, p => match p with
    | [(x,y)] => decide (x ≠ 0 ∧ y = 0)
    | _ => false
  | k+1, p =>
    let q := p.reverse
    let b := (p.headD (0,0)).1
    let a := (q.headD (0,0)).1
    let r := reduceRow (mix a b p q).tail
    decide (b^2 < a^2 ∧ 0 < r.1 ∧
      mix a b p q = (0,0) :: scale (r.1,0) r.2 ∧
      mix a b q p = scale (r.1,0) r.2.reverse ++ [(0,0)]) &&
      check k r.2

theorem certificate : check 8 poly = true := by decide +kernel

private theorem mix_ev (a b : ℤ) (p q : Poly) (u : ℂ) :
    ev I u (mix a b p q) = a * ev I u p - b * ev I u q := by
  rw [mix, ev_plus, ev_scale I u I_mul_I, ev_scale I u I_mul_I]
  simp [embed,sub_eq_add_neg]

def Good (x y : ℂ) : Prop := x ≠ 0 ∧ ‖y‖ ≤ ‖x‖

private theorem step (a b : ℤ) (x y : ℂ) (h : b^2 < a^2)
    (hxy : Good (a*x-b*y) (a*y-b*x)) : Good x y := by
  have hn : ‖y‖ ≤ ‖x‖ := by
    have hab : 0 < (a:ℝ)^2 - (b:ℝ)^2 := sub_pos.mpr (by exact_mod_cast h)
    have hh := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hxy.2
    have hd : ‖(a:ℂ)*x-b*y‖^2 - ‖(a:ℂ)*y-b*x‖^2 =
        ((a:ℝ)^2 - (b:ℝ)^2) * (‖x‖^2 - ‖y‖^2) := by
      simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,intCast_re,intCast_im]
      ring
    have := nonneg_of_mul_nonneg_right (hd ▸ sub_nonneg.mpr hh) hab
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp this)
  refine ⟨?_, hn⟩
  intro hx
  have hy : y = 0 := norm_le_zero_iff.mp (by simpa [hx] using hn)
  exact hxy.1 (by simp [hx,hy])

theorem schur (u : ℂ) (hu : 1 ≤ ‖u‖) (k : ℕ) (p : Poly) (hp : check k p = true) :
    Good (ev I u p) (ev I u p.reverse) := by
  induction k generalizing p with
  | zero =>
    match p with
    | [] => contradiction
    | [(x,y)] =>
      simp only [check,decide_eq_true_eq] at hp
      simp [Good, ev, embed, hp.2, hp.1]
    | _::_::_ => contradiction
  | succ k ih =>
    let q := p.reverse
    let b := (p.headD (0,0)).1
    let a := (q.headD (0,0)).1
    let r := reduceRow (mix a b p q).tail
    rw [check] at hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨⟨hab, hd, hpq,hqp⟩,hr⟩ := hp
    have hrec := ih r.2 hr
    apply step a b _ _ hab
    rw [← mix_ev,← mix_ev,hpq,hqp,ev_append,ev,embed_zero,zero_add,
      ev_scale I u I_mul_I,ev_scale I u I_mul_I]
    have hn : embed I (r.1,0) ≠ 0 := by
      have ht : r.1 ≠ 0 := Nat.ne_of_gt hd
      simp [embed, ht]
    refine ⟨mul_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hu))
      (mul_ne_zero hn hrec.1),?_⟩
    rw [norm_mul, norm_mul, norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hrec.2 (norm_nonneg _))
      (le_mul_of_one_le_left (by positivity) hu)

theorem separation (z : ℂ) (hoff : ∀ a ∈ sites, z ≠ point I a)
    (hz : cauchy I z sites = 0) : 1 < ‖z‖ := by
  have hne : z ≠ 0 := by
    have h := hoff (site 0 0 54698) (by decide +kernel)
    simpa [site,point,root,embed] using h
  by_contra! hsmall
  have hu : 1 ≤ ‖z⁻¹‖ := by
    rw [norm_inv]
    exact one_le_inv₀ (norm_pos_iff.mpr hne) |>.mpr hsmall
  have hn := numerator_identity I z⁻¹ z I_mul_I (inv_mul_cancel₀ hne)
    sites (off_support cm I z sites hoff)
  rw [normalized cm I z sites hoff,hz,mul_zero,mul_zero,zero_mul] at hn
  exact (schur _ hu 8 _ certificate).1 hn

private theorem cover (a : Atom) (ha : a ∈ sites) :
    ‖point I a - 97774 / 100000‖ ≤ (99990 / 100000 : ℝ) := by
  have hs : sites.all (fun s => decide
      ((100000*s.x - 97774*D)^2 + (100000*s.y)^2 ≤ (99990*D)^2)) = true :=
    by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp hs a ha)
  have hn : ((↑(10^10 * 99990 : ℕ)) : ℤ) = 99990 * D := by decide +kernel
  rw [← hn] at h
  have hh := (ce.gaussian _ _ _).mpr h
  have he : (D:ℂ) * (100000 * point I a - 97774) =
      ((100000*a.x - 97774*D : ℤ) : ℂ) + ((100000*a.y : ℤ) : ℂ)*I := by
    have he' := scaled_point cm I a
    unfold root embed at he'
    push_cast
    rw [mul_sub, ← mul_assoc, mul_comm (D:ℂ), mul_assoc, he']; ring
  rw [← he] at hh
  have h0 : (↑(10^10 : ℕ) : ℂ) = (D:ℂ) := by norm_num [D]
  rw [← h0] at hh
  have hx := ce.cancel _ (10^10) 99990 (by decide) hh
  change ‖100000 * point I a - 97774‖ ≤ ((99990 : ℕ) : ℝ) at hx
  rw [show 100000 * point I a - 97774 =
      100000 * (point I a - 97774/100000) by ring, norm_mul] at hx
  norm_num at hx
  linarith

/-- A nine-site counterexample with the unique least mass at 0. -/
theorem counterexample :
    ∃ μ : List (ℂ × ℝ), μ.length = 9 ∧ (μ.map Prod.fst).Nodup ∧
      (μ.map Prod.snd).sum = 1 ∧ (∀ p ∈ μ, 0 < p.2) ∧
      ((0 : ℂ), (54698 / 500000 : ℝ)) ∈ μ ∧
      (∀ p ∈ μ, p.1 ≠ 0 → 54698 / 500000 < p.2) ∧
      (∀ p ∈ μ, ‖p.1 - 97774 / 100000‖ ≤ (99990 / 100000 : ℝ)) ∧
      ∀ z : ℂ, (∀ p ∈ μ, z ≠ p.1) →
        (μ.map (fun p => (p.2 : ℂ) / (z - p.1))).sum = 0 →
        1 < ‖z‖ := by
  have distinct : sites.Pairwise (fun a b => (a.x,a.y) ≠ (b.x,b.y)) := by decide +kernel
  have hs : sites.all (fun a =>
      decide (a = site 0 0 54698 ∨ 54698 < a.w)) = true := by decide +kernel
  have hb (a : Atom) (ha : a ∈ sites) := of_decide_eq_true (List.all_eq_true.mp hs a ha)
  have ho : point I (site 0 0 54698) = 0 := by simp [point,root,embed,site]
  refine ⟨sites.map unpack, by rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact List.Pairwise.map (point I)
      (fun a b h he => h (points_distinct cm I ce a b he)) distinct
  · norm_num [sites, unpack, site]
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have hpos : 0 < a.w := by
      rcases hb a ha with h | h
      · subst a; decide
      · omega
    exact div_pos (by exact_mod_cast hpos : (0:ℝ) < a.w) (by norm_num)
  · apply List.mem_map.mpr
    exact ⟨site 0 0 54698, by decide +kernel, by simp [unpack,ho]; rfl⟩
  · intro p hp hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    rcases hb a ha with h | h
    · subst a; exact False.elim (hne ho)
    · exact div_lt_div_of_pos_right (by exact_mod_cast h : (54698:ℝ) < a.w) (by norm_num)
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact cover a ha
  · intro z hoff h
    rw [cauchy_eq] at h
    exact separation z (fun a ha => hoff (unpack a) (List.mem_map_of_mem ha)) h

end Weighted.Nine
#print axioms Weighted.Nine.counterexample
