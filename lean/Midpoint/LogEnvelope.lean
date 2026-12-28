-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LogCeiling
public import Midpoint.Segment
public import Midpoint.LogPower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def evenBound (x : ℝ) := 2/5 - 207/200*x - 3/16*x*(1-x) - Real.log (1-x)/2
def oddBound (x : ℝ) := (7/10 - Real.log (1-x))/2

def SegValue (f : ℝ → ℝ) (v : ℝ) : Prop := Integrable f seg ∧ (∫ x, f x ∂seg) = v

theorem SegValue.add {f g : ℝ → ℝ} {a b : ℝ} (hf : SegValue f a) (hg : SegValue g b) :
    SegValue (fun x => f x + g x) (a+b) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem seg_term (n k : ℕ) (a : ℝ) :
    SegValue (fun x => a * (x^n * (-Real.log x)^k))
      (a * ((k.factorial:ℝ) / ((n:ℝ)+1)^(k+1))) := by
  obtain ⟨hi,he⟩ := log_power_integral n k
  exact ⟨hi.const_mul _,by rw [integral_const_mul,seg,he]⟩

theorem SegValue.upper {f : ℝ → ℝ} {a b : ℝ} (hf : SegValue f a)
    {g : ℝ → ℝ} (he : ∀ x, f x = g (1-x)) (h : a ≤ b) :
    Integrable g seg ∧ (∫ x, g x ∂seg) ≤ b := by
  have he' : g = fun x => f (1-x) := by funext x; rw [he,sub_sub_cancel]
  rw [he', seg_reflect]
  exact ⟨seg_integrable_reflect f hf.1,hf.2.trans_le h⟩

theorem oddBound_sq :
    Integrable (fun x => oddBound x ^ 2) seg ∧
    (∫ x, oddBound x ^ 2 ∂seg) ≤ 973/1000 := by
  have h := (seg_term 0 0 (49/400))
    |>.add (seg_term 0 1 (7/20))
    |>.add (seg_term 0 2 (1/4))
  apply h.upper
  · intro x
    dsimp [oddBound]
    rw [sub_sub_cancel]
    ring
  · norm_num [Nat.factorial]

theorem evenBound_sq :
    Integrable (fun x => evenBound x ^ 2 - 3/20 * evenBound x) seg ∧
    (∫ x, evenBound x ^ 2 - 3/20 * evenBound x ∂seg) ≤ 158/1000 := by
  let a : ℝ := -127/200
  let b : ℝ := 339/400
  let c : ℝ := 3/16
  let d : ℝ := 1/2
  have h := (seg_term 0 0 (a^2-3/20*a))
    |>.add (seg_term 1 0 (2*a*b-3/20*b))
    |>.add (seg_term 2 0 (b^2+2*a*c-3/20*c))
    |>.add (seg_term 3 0 (2*b*c))
    |>.add (seg_term 4 0 (c^2))
    |>.add (seg_term 0 1 (2*a*d-3/20*d))
    |>.add (seg_term 1 1 (2*b*d))
    |>.add (seg_term 2 1 (2*c*d))
    |>.add (seg_term 0 2 (d^2))
  apply h.upper
  · intro x
    dsimp [a,b,c,d,evenBound]
    rw [sub_sub_cancel]
    ring
  · norm_num [a,b,c,d,Nat.factorial]

theorem evenBound_cube :
    Integrable (fun x => evenBound x ^ 3) seg ∧
    (∫ x, evenBound x ^ 3 ∂seg) ≤ 1/4 := by
  let a : ℝ := -127/200
  let b : ℝ := 339/400
  let c : ℝ := 3/16
  let d : ℝ := 1/2
  have h := (seg_term 0 0 (a^3))
    |>.add (seg_term 1 0 (3*a^2*b))
    |>.add (seg_term 2 0 (3*a^2*c+3*a*b^2))
    |>.add (seg_term 3 0 (6*a*b*c+b^3))
    |>.add (seg_term 4 0 (3*a*c^2+3*b^2*c))
    |>.add (seg_term 5 0 (3*b*c^2))
    |>.add (seg_term 6 0 (c^3))
    |>.add (seg_term 0 1 (3*a^2*d))
    |>.add (seg_term 1 1 (6*a*b*d))
    |>.add (seg_term 2 1 (3*b^2*d+6*a*c*d))
    |>.add (seg_term 3 1 (6*b*c*d))
    |>.add (seg_term 4 1 (3*c^2*d))
    |>.add (seg_term 0 2 (3*a*d^2))
    |>.add (seg_term 1 2 (3*b*d^2))
    |>.add (seg_term 2 2 (3*c*d^2))
    |>.add (seg_term 0 3 (d^3))
  apply h.upper
  · intro x
    dsimp [a,b,c,d,evenBound]
    rw [sub_sub_cancel]
    ring
  · norm_num [a,b,c,d,Nat.factorial]

end Midpoint
