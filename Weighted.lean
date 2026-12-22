import Std

/-!
Exact rational witness for Conjecture 9 (KPPSS, arXiv:1010.5167, p. 21).
The support consists of points (x + iy)/D with weights w/500000.
-/

namespace Weighted

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev G := Int × Int

structure Atom where
  x : Int
  y : Int
  w : Nat
deriving DecidableEq, Repr

def D : Int := 10^10

def add (a b : G) : G := (a.1+b.1, a.2+b.2)
def mul (a b : G) : G := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)

abbrev Poly := List G

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: plus p q

def scale (a : G) (p : Poly) := p.map (mul a)

/-- Multiply by D*z-(x+iy), highest coefficient first. -/
def linear (a : Atom) (p : Poly) : Poly :=
  plus (scale (D,0) p ++ [(0,0)]) ((0,0) :: scale (-a.x,-a.y) p)

/-- Denominator and weighted logarithmic derivative numerator.
    Each new summand has numerator w*D because 1/(z-a/D) = D/(D*z-a). -/
def build : List Atom → Poly × Poly
  | [] => ([(1,0)],[])
  | a::l =>
    let (p,q) := build l
    (linear a p, plus (linear a q) (scale (a.w*D,0) p))

section FieldProof
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

variable {C : Type} [Field C]

/-- Bounds on complex modulus at integer radii, expressed without a real-number API.
    Read B x n as |x| ≤ n. -/
structure Modulus (C : Type) [Field C] where
  B : C → Nat → Prop
  integer : ∀ x : Int, ∀ n : Nat, B (x : C) n ↔ x.natAbs ≤ n
  triangle : ∀ {x y : C} {m n : Nat}, B x m → B y n → B (x+y) (m+n)
  product : ∀ {x y : C} {m n : Nat}, B x m → B y n → B (x*y) (m*n)
  inverse : ∀ (x : C) (n : Nat), ¬ B ((n:C)*x) 1 → B x⁻¹ n

def embed (I : C) (a : G) : C := (a.1:C) + (a.2:C)*I

theorem embed_zero (I : C) : embed I (0,0) = 0 := by
  simp only [embed, Ring.intCast_zero]
  grind

private theorem embed_add (I : C) (a b : G) :
    embed I (add a b) = embed I a + embed I b := by
  simp only [embed, add, Ring.intCast_add]
  grind

private theorem embed_mul (I : C) (hI : I*I = -1) (a b : G) :
    embed I (mul a b) = embed I a * embed I b := by
  simp only [embed, mul, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul]
  grind

/-- Highest-degree coefficient first, evaluated after dividing by the highest
    power of z, so the Horner variable is u=1/z. -/
def ev (I u : C) : Poly → C
  | [] => 0
  | a::p => embed I a + u*ev I u p

theorem ev_plus (I u : C) (p q : Poly) :
    ev I u (plus p q) = ev I u p + ev I u q := by
  induction p generalizing q with
  | nil => rw [plus,ev]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [plus, ev]; grind
    | cons b q => rw [plus,ev,ev,ev,ih,embed_add]; grind

theorem ev_scale (I u : C) (hI : I*I = -1) (a : G) (p : Poly) :
    ev I u (scale a p) = embed I a * ev I u p := by
  unfold scale
  induction p with
  | nil => rw [List.map_nil, ev]; grind
  | cons b p ih => rw [List.map_cons, ev, ev, ih, embed_mul I hI]; grind

theorem ev_append (I u : C) (p : Poly) :
    ev I u (p ++ [(0,0)]) = ev I u p := by
  induction p with
  | nil => simp only [List.nil_append,ev,embed_zero]; grind
  | cons a p ih => rw [List.cons_append,ev,ev,ih]

def root (I : C) (a : Atom) := embed I (a.x,a.y)

private theorem ev_linear (I u : C) (hI : I*I = -1) (a : Atom) (p : Poly) :
    ev I u (linear a p) = ((D:C) - u*root I a) * ev I u p := by
  rw [linear, ev_plus, ev_append, ev_scale I u hI, ev, embed_zero, ev_scale I u hI]
  simp only [root,embed,Ring.intCast_zero,Ring.intCast_neg]
  grind

/-- The Cauchy transform multiplied by the positive total mass 500000. -/
def transform (I z : C) : List Atom → C
  | [] => 0
  | a::l => (a.w:C) * (D:C) * ((D:C)*z-root I a)⁻¹ + transform I z l

def offSupport (I z : C) (l : List Atom) : Prop :=
  ∀ a ∈ l, (D:C)*z-root I a ≠ 0

theorem numerator_identity (I u z : C) (hI : I*I = -1) (hu : u*z = 1)
    (l : List Atom) (hoff : offSupport I z l) :
    ev I u (build l).2 = z * transform I z l * ev I u (build l).1 := by
  induction l with
  | nil => simp only [build,ev,transform]; grind
  | cons a l ih =>
    have hrec := ih (fun b hb => hoff b (List.mem_cons_of_mem _ hb))
    have hden := Field.mul_inv_cancel (hoff a (by simp))
    have hx : z*((D:C)-u*root I a)*((D:C)*z-root I a)⁻¹ = 1 := by
      rw [show z*((D:C)-u*root I a) = (D:C)*z-root I a by grind]
      exact hden
    rw [build, transform]
    simp only [ev_plus, ev_linear I u hI, ev_scale I u hI, hrec]
    have hw : embed I ((a.w : Int)*D,0) = (a.w:C)*(D:C) := by
      simp only [embed,Ring.intCast_mul,Ring.intCast_natCast,Ring.intCast_zero]
      grind
    rw [hw]
    grind

/-- The two standard Euclidean-modulus facts needed for the covering argument. -/
structure Euclidean (N : Modulus C) (I : C) : Prop where
  gaussian : ∀ (x y : Int) (n : Nat),
    N.B ((x:C)+(y:C)*I) n ↔ x^2 + y^2 ≤ (n:Int)^2
  cancel : ∀ (x : C) (d n : Nat), 0 < d → N.B ((d:C)*x) (d*n) → N.B x n

def point (I : C) (a : Atom) := root I a * (D:C)⁻¹

private theorem positive_ne (N : Modulus C) (m : Int) (hm : 0 < m) : (m:C) ≠ 0 := by
  intro hc
  have h0 := (N.integer 0 0).mpr (by decide)
  rw [Ring.intCast_zero, ←hc] at h0
  have h := (N.integer m 0).mp h0
  omega

theorem scaled_point (N : Modulus C) (I : C) (a : Atom) :
    (D:C)*point I a = root I a := by
  have h := Field.mul_inv_cancel (positive_ne N D (by decide))
  unfold point
  grind

private theorem gaussian_injective (N : Modulus C) (I : C) (E : Euclidean N I)
    (x y : Int) (h : (x:C)+(y:C)*I = 0) : x = 0 ∧ y = 0 := by
  have h0 := (N.integer 0 0).mpr (by decide)
  rw [Ring.intCast_zero, ←h] at h0
  have h1 := (E.gaussian x y 0).mp h0
  have hx : x ≠ 0 → 0 < x^2 := by
    intro hne
    rw [Int.pow_succ, Int.pow_one]
    by_cases hpos : 0 < x
    · exact Int.mul_pos hpos hpos
    · have h2 := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
      rw [Int.neg_mul_neg] at h2
      exact h2
  have hy : y ≠ 0 → 0 < y^2 := by
    intro hne
    rw [Int.pow_succ, Int.pow_one]
    by_cases hpos : 0 < y
    · exact Int.mul_pos hpos hpos
    · have h2 := Int.mul_pos (show 0 < -y by omega) (show 0 < -y by omega)
      rw [Int.neg_mul_neg] at h2
      exact h2
  by_cases h2 : x = 0 <;> by_cases h3 : y = 0
  · exact ⟨h2,h3⟩
  · subst x; have hh := hy h3; simp at h1; omega
  · subst y; have hh := hx h2; simp at h1; omega
  · have h4 := hx h2
    have h5 := hy h3
    simp at h1
    omega

theorem points_distinct (N : Modulus C) (I : C) (E : Euclidean N I)
    (a b : Atom) (h : point I a = point I b) : (a.x,a.y) = (b.x,b.y) := by
  have h1 := scaled_point N I a
  have h2 := scaled_point N I b
  have h3 : root I a = root I b := by rw [←h1, ←h2, h]
  simp only [root,embed] at h3
  have h4 := gaussian_injective N I E (a.x-b.x) (a.y-b.y)
    (by rw [Ring.intCast_sub,Ring.intCast_sub]; grind)
  have hx : a.x=b.x := by omega
  have hy : a.y=b.y := by omega
  rw [hx,hy]


/-- The original weights are rational probabilities with denominator 500000. -/
def mass (a : Atom) : C := (a.w:C) * (500000:C)⁻¹

def cauchy (I z : C) : List Atom → C
  | [] => 0
  | a::l => mass a * (z - point I a)⁻¹ + cauchy I z l

private theorem total_ne (N : Modulus C) : (500000:C) ≠ 0 := by
  have h := positive_ne N 500000 (by decide)
  rw [Ring.intCast_ofNat] at h
  exact h

theorem off_support (N : Modulus C) (I z : C) (l : List Atom)
    (hoff : ∀ a ∈ l, z ≠ point I a) : offSupport I z l := by
  intro a ha h
  have hd := Field.mul_inv_cancel (positive_ne N D (by decide))
  apply hoff a ha
  unfold point
  grind

theorem normalized (N : Modulus C) (I z : C) (l : List Atom)
    (hoff : ∀ a ∈ l, z ≠ point I a) :
    transform I z l = 500000 * cauchy I z l := by
  induction l with
  | nil => rw [transform,cauchy]; grind
  | cons a l ih =>
    have h1 := off_support N I z (a::l) hoff a (by simp)
    have h2 : z-point I a ≠ 0 := by
      have hz := hoff a (by simp)
      grind
    have hd := Field.mul_inv_cancel h1
    have hp := Field.mul_inv_cancel h2
    have hpoint := scaled_point N I a
    have hi : (D:C)*((D:C)*z-root I a)⁻¹ = (z-point I a)⁻¹ := by
      have he : ((D:C)*z-root I a) = (D:C)*(z-point I a) := by grind
      rw [he] at hd ⊢
      grind
    have ht := Field.mul_inv_cancel (total_ne N)
    have hrec := ih (fun b hb => hoff b (List.mem_cons_of_mem _ hb))
    rw [transform,cauchy,hrec,mass]
    grind
end FieldProof
end Weighted
