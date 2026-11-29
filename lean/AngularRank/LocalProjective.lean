import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-! # Projective classes in Lemma 5.1

Over a quotient of the valuation ring we use unimodular pairs modulo unit
multiples. All arguments also apply to the zero ring, the quotient at level zero.
-/

namespace AngularRank.LocalProjective

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A representative of a point of the projective line in Section 5. -/
structure Point (R : Type*) [CommRing R] where
  x : R
  y : R
  primitive : ∃ s t, s * x + t * y = 1

namespace Point

def det (a b : Point R) := a.x * b.y - a.y * b.x
def dot (a b : Point R) := a.x * b.x + a.y * b.y

def map (f : R →+* S) (a : Point R) : Point S where
  x := f a.x
  y := f a.y
  primitive := by
    obtain ⟨s,t,h⟩ := a.primitive
    exact ⟨f s, f t, by simpa using congrArg f h⟩

def rot (a : Point R) : Point R where
  x := -a.y
  y := a.x
  primitive := by
    obtain ⟨s,t,h⟩ := a.primitive
    exact ⟨-t, s, by simpa [add_comm] using h⟩

def Rel (a b : Point R) := ∃ r : Rˣ, b.x = r * a.x ∧ b.y = r * a.y

instance setoid : Setoid (Point R) where
  r := Rel
  iseqv := {
    refl := fun _ => ⟨1, by simp, by simp⟩
    symm := by
      rintro a b ⟨r,h,k⟩
      exact ⟨r⁻¹, by simp [h, ← mul_assoc], by simp [k, ← mul_assoc]⟩
    trans := by
      rintro a b c ⟨r,h,k⟩ ⟨s,h',k'⟩
      exact ⟨s*r, by simp [h',h,mul_assoc], by simp [k',k,mul_assoc]⟩ }

/-- Lemma 5.1(b) over the quotient ring, including the zero ring. -/
theorem rel_iff_det (a b : Point R) : Rel a b ↔ a.det b = 0 := by
  constructor
  · rintro ⟨r,h,k⟩
    simp only [det,h,k]
    ring
  intro hd
  obtain ⟨s,t,h⟩ := a.primitive
  obtain ⟨p,q,hb⟩ := b.primitive
  let r := s*b.x+t*b.y
  dsimp only [det] at hd
  have hx : b.x = r*a.x := by dsimp [r]; linear_combination -b.x*h - t*hd
  have hy : b.y = r*a.y := by dsimp [r]; linear_combination -b.y*h + s*hd
  have hr : r * (p*a.x+q*a.y) = 1 := by rw [hx,hy] at hb; linear_combination hb
  exact ⟨Units.mkOfMulEqOne r _ hr, hx, hy⟩

end Point

abbrev Line (R : Type*) [CommRing R] := Quotient (Point.setoid (R := R))
def cls (a : Point R) : Line R := Quotient.mk _ a

/-- The twist of Lemma 5.1 is induced by rotation through a right angle. -/
def twist : Line R → Line R := Quotient.map Point.rot (by
  rintro a b ⟨r,h,k⟩
  exact ⟨r, by simp [Point.rot,k], h⟩)

/-- In Lemma 5.1 the second quarter turn multiplies a representative by the unit −1. -/
theorem twist_involutive : Function.Involutive (twist (R := R)) := by
  intro z
  induction z using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    exact ⟨-1, by simp [Point.rot], by simp [Point.rot]⟩

/-- Equality of the projective classes in Lemma 5.1(b) is detected by the determinant. -/
theorem cls_eq (a b : Point R) : cls a = cls b ↔ a.det b = 0 :=
  Quotient.eq.trans (a.rel_iff_det b)

/-- Lemma 5.1(a). Taking the two arguments equal gives the fixed-class criterion (c). -/
theorem twist_cls_eq (a b : Point R) : twist (cls a) = cls b ↔ a.dot b = 0 := by
  change cls a.rot = cls b ↔ _
  rw [cls_eq]
  have h : a.rot.det b = -(a.dot b) := by simp [Point.det,Point.dot,Point.rot]; ring
  simp [h]

end AngularRank.LocalProjective
