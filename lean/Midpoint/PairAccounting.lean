-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairCharges

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {n : ℕ} {K : Set (Space n)} {δ ε κ a : ℝ}

theorem Expected.fst {f : α → ℝ} {m : ℝ} (h : Expected μ f m) (hf : Measurable f) :
    Expected (μ.prod μ) (fun p => f p.1) m :=
  ⟨(measurePreserving_fst.integrable_comp hf.aestronglyMeasurable).mpr h.1,
    (transfer measurePreserving_fst hf).trans h.2⟩

theorem Expected.snd {f : α → ℝ} {m : ℝ} (h : Expected μ f m) (hf : Measurable f) :
    Expected (μ.prod μ) (fun p => f p.2) m :=
  ⟨(measurePreserving_snd.integrable_comp hf.aestronglyMeasurable).mpr h.1,
    (transfer measurePreserving_snd hf).trans h.2⟩

def longZ (K : Set (Space n)) (i : Fin n) (δ : ℝ) (x : Space n) :=
  longDev δ (meanLength K i) (B K i x)

def shortProb (K : Set (Space n)) (i : Fin n) (δ : ℝ) :=
  (Face.μ n).real {x | B K i x < 1-δ}

def longMean (K : Set (Space n)) (i : Fin n) (δ : ℝ) :=
  ∫ x, longZ K i δ x ∂Face.μ n

theorem shortProb_mean (hK : Inside K) (i : Fin n) (δ : ℝ) :
    Expected (Face.μ n) (fun x => 1-nearMark δ (B K i x)) (shortProb K i δ) := by
  refine ⟨(nearMark_unit (B_unit hK i) δ).compl.int,?_⟩
  have he : (fun x => 1-nearMark δ (B K i x)) =
      {x | B K i x < 1-δ}.indicator (1 : Density n) := by
    ext x
    rcases lt_or_ge (B K i x) (1-δ) with h|h
    · rw [indicator_of_mem (show x ∈ {x | B K i x < 1-δ} from h),nearMark,ite_eq_right h.not_ge]
      simp
    rw [indicator_of_notMem (show x ∉ {x | B K i x < 1-δ} from h.not_gt),nearMark,ite_eq_left h]
    simp
  rw [he]
  exact integral_indicator_one (measurableSet_lt (B_meas hK.body i) measurable_const)

theorem tinyMark_mean (hK : Inside K) (i : Fin n) (δ : ℝ) :
    Expected (Face.μ n) (fun x => tinyMark δ (B K i x)) ((Face.μ n).real (shortSide K i δ)) := by
  refine ⟨(tinyMark_unit (B_unit hK i) δ).int,?_⟩
  have he : (fun x => tinyMark δ (B K i x)) = (shortSide K i δ).indicator (1 : Density n) := by
    ext x
    by_cases hx : 0 < B K i x ∧ B K i x < 1-δ
    · rw [tinyMark,ite_eq_left hx,indicator_of_mem (show x ∈ shortSide K i δ from hx)]; rfl
    rw [tinyMark,ite_eq_right hx,indicator_of_notMem (show x ∉ shortSide K i δ from hx)]
  rw [he]
  exact integral_indicator_one (shortSide_meas hK i δ)

theorem farBonus_mean (hK : Inside K) (i : Fin n) (a δ : ℝ) :
    Expected (Face.μ n) (fun x => farBonus a δ (B K i x))
      (farPenalty K i a δ + δ^2/4 * farWeight K i a δ) := by
  have hl : Expected (Face.μ n) (fun x => farLog a δ (B K i x)) (farPenalty K i a δ) :=
    ⟨farLog_int hK i _ _,rfl⟩
  exact hl.add ((farCube_unit hK i a δ).bdd.expect.scale _)

theorem nearTerm_expected (hK : Inside K) (i : Fin n) (δ : ℝ) :
    Expected (onPair n) (fun p => nearTerm δ (meanLength K i) (B K i p.1) (B K i p.2))
      (2*nearVar K i δ + 2*longMean K i δ ^2 - 102*nearVar K i δ*shortProb K i δ) := by
  have hZ : Expected (Face.μ n) (longZ K i δ) (longMean K i δ) :=
    (longDev_bdd (B_unit hK i) (meanLength_mem hK i) δ).expect
  have hN : Expected (Face.μ n) (fun x => longZ K i δ x ^ 2) (nearVar K i δ) :=
    (longDev_sq_unit hK i δ).bdd.expect
  have hm : Measurable (fun x => longZ K i δ x ^ 2) := (longDev_sq_unit hK i δ).meas
  have ht := shortProb_mean hK i δ
  have he := (((hN.fst hm).add (hN.snd hm)).add ((hZ.prod hZ).scale 2)).sub
    (((hN.prod ht).add (ht.prod hN)).scale 51)
  unfold onPair
  convert he using 1
  · ext p; unfold nearTerm missTerm longZ; ring
  · ring

theorem farPay_expected (hK : Inside K) (i : Fin n) (a δ ε : ℝ) :
    Expected (onPair n) (fun p => farPay a δ ε (B K i p.1) (B K i p.2))
      (2*(1-loss K)*(farPenalty K i a δ + δ^2/4 * farWeight K i a δ) -
        6*ε*(Face.μ n).real (shortSide K i δ)) := by
  have hb : Expected (Face.μ n) (B K i) (1-loss K) := ⟨(B_unit hK i).int,B_mean hK i⟩
  have hh := farBonus_mean hK i a δ
  have ht := tinyMark_mean hK i δ
  have hm := (tinyMark_unit (B_unit hK i) δ).meas
  have he := ((hh.prod hb).add (hb.prod hh)).sub (((ht.fst hm).add (ht.snd hm)).scale (3*ε))
  exact ⟨he.1,he.2.trans (by ring)⟩

def nearSum (K : Set (Space n)) (i : Fin n) (δ : ℝ) :=
  2*nearVar K i δ + 2*longMean K i δ ^2 - 102*nearVar K i δ*shortProb K i δ
def farSum (K : Set (Space n)) (i : Fin n) (a δ ε : ℝ) :=
  2*(1-loss K)*(farPenalty K i a δ + δ^2/4 * farWeight K i a δ) -
    6*ε*(Face.μ n).real (shortSide K i δ)

theorem stepPay_expected (hK : Inside K) (i : Fin n) (a δ ε : ℝ) :
    Expected (onPair n) (fun p => stepPay a δ ε (meanLength K i) (B K i p.1) (B K i p.2))
      (bandFactor δ * nearSum K i δ + farSum K i a δ ε) :=
  ((nearTerm_expected hK i δ).scale _).add (farPay_expected hK i a δ ε)

theorem longZ_test (hK : Inside K) (i : Fin n) (δ : ℝ) :
    Measurable (longZ K i δ) ∧ (∀ x, |longZ K i δ x| ≤ 1) ∧ SignTest (longZ K i δ) := by
  refine ⟨(longDev_meas _ _).comp (B_meas hK.body i),
    fun x => longDev_abs (hK.range i x) (meanLength_mem hK i) δ,?_⟩
  intro x y h
  unfold longZ; rw [B_sign hK i x y h]

theorem signed_avg_facts {f : Density n} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Measurable (midpointAverage f) ∧ (∀ s, |midpointAverage f s| ≤ 1) ∧
    (∫ s, midpointAverage f s ∂centers n) = ∫ x, f x ∂Face.μ n := by
  have hv : BTest f := ⟨hf,1,hb⟩
  have he := hv.comp (show Measurable (fun p : Space n × Space n => p.1+offset p.1 p.2)
    by unfold offset; fun_prop)
  refine ⟨(he.avg (Face.μ n)).meas,fun s => ?_,?_⟩
  · simpa [midpointAverage] using norm_integral_le_of_norm_le_const (μ := Face.μ n)
      (f := fun z => f (s+offset s z)) (C := 1) (ae_of_all _ fun z => by simpa using hb (s+offset s z))
  have h := pairedMean_expected (hv.comp (measurable_fst (β := Space n)))
  exact h.2.trans (transfer measurePreserving_fst hf)

theorem longZ_second (hK : Inside K) (i : Fin n) (δ : ℝ) :
    (∫ s, midpointAverage (longZ K i δ) s ^ 2 ∂centers n) ≤
      2/5 * nearVar K i δ + 3/5*(longMean K i δ)^2 := by
  obtain ⟨hm,hb,hs⟩ := longZ_test hK i δ
  obtain ⟨hg,hg',he⟩ := signed_avg_facts hm hb
  have hi : MemLp (longZ K i δ) 2 (Face.μ n) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hb x)
  have hj : MemLp (midpointAverage (longZ K i δ)) 2 (centers n) :=
    MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hg' x)
  have h := signed_contraction hm hb hs
  rw [variance,variance,← ProbabilityTheory.variance_eq_integral hg.aemeasurable,
    ← ProbabilityTheory.variance_eq_integral hm.aemeasurable,
    ProbabilityTheory.variance_eq_sub hj,ProbabilityTheory.variance_eq_sub hi,he] at h
  simp only [Pi.pow_apply] at h
  change _ ≤ 2/5*(∫ x, longZ K i δ x ^ 2 ∂Face.μ n) + _
  unfold longMean
  linarith only [h]

theorem basePay_formula (hK : Inside K) (i : Fin n) (a δ ε : ℝ) :
    (∫ s, basePay K i a δ ε s ∂centers n) =
      bandFactor δ * nearSum K i δ + farSum K i a δ ε -
      bandFactor δ * (22/5) * (∫ s, midpointAverage (longZ K i δ) s ^ 2 ∂centers n) := by
  have hb := (B_unit hK i).comp (measurable_fst (α := Space n) (β := Space n))
  have hc := (B_unit hK i).comp (measurable_snd (α := Space n) (β := Space n))
  have ht := pairedMean_expected (stepPay_bdd hb hc (meanLength_mem hK i) a δ ε)
  have he := stepPay_expected hK i a δ ε
  obtain ⟨hm,hb',_⟩ := longZ_test hK i δ
  obtain ⟨hf,hf',_⟩ := signed_avg_facts hm hb'
  have hv : BTest (midpointAverage (longZ K i δ)) := ⟨hf,1,hf'⟩
  have hp := ht.sub (hv.sq.expect.scale (bandFactor δ * (22/5)))
  exact hp.2.trans (congrArg (fun u => u - bandFactor δ * (22/5) *
    (∫ s, midpointAverage (longZ K i δ) s ^ 2 ∂centers n)) he.2)

end Midpoint
