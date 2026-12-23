import IGBlueprint.Lib.N79_1FedBevCrv
import IGBlueprint.Lib.N79_1FedPsdDet

/-!
# `BadEvent` of node 79.1: doors with a continuous chart

`Th c ε`: the continuous functions on the half disc `low` of a door, a Polish space. `drs`: the door of such a function. `OnE`: `Door.On` without the branch of the argument; `on_iff`:
the branch exists. `OnE_meas`: `OnE` is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The half disc of a door. -/
def lowS (c ε : ℚ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < 2 * (ε : ℝ)}

/-- The open half disc. -/
def upS (c ε : ℚ) : Set ℂ := {ζ | 0 < ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < 2 * (ε : ℝ)}

theorem up_low {c ε : ℚ} : upS c ε ⊆ lowS c ε := fun _ h => ⟨h.1.le, h.2⟩

theorem up_open (c ε : ℚ) : IsOpen (upS c ε) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (f := fun ζ : ℂ => ‖ζ + ((c : ℝ) : ℂ)‖) (by fun_prop) continuous_const)

theorem up_points (c ε : ℚ) : points (halfDisc (c : ℝ) (2 * (ε : ℝ))) = upS c ε := (up_open c ε).interior_eq

instance low_lc (c ε : ℚ) : LocallyCompactSpace (lowS c ε) :=
  ((isClosed_le continuous_const Complex.continuous_im).isLocallyClosed.inter
    (isOpen_lt (f := fun ζ : ℂ => ‖ζ + ((c : ℝ) : ℂ)‖) (by fun_prop) continuous_const).isLocallyClosed).locallyCompactSpace

/-- The continuous functions on the half disc. -/
abbrev Th (c ε : ℚ) : Type := C(lowS c ε, ℂ)

instance th_polish (c ε : ℚ) : PolishSpace (Th c ε) := LQGMetric.polishSpace_continuousMap _ _

variable {c ε : ℚ}

open Classical in
/-- The extension by `0`. -/
def exv (Θ : Th c ε) (ζ : ℂ) : ℂ := if h : ζ ∈ lowS c ε then Θ ⟨ζ, h⟩ else 0

theorem exv_of (Θ : Th c ε) {ζ : ℂ} (h : ζ ∈ lowS c ε) : exv Θ ζ = Θ ⟨ζ, h⟩ := dite_eq_left h

/-- The door of a continuous function. -/
def drs (Θ : Th c ε) (α : ℂ → ℝ) : Door := ⟨c, ε, exv Θ, α⟩

theorem exv_cont (Θ : Th c ε) : ContinuousOn (exv Θ) (lowS c ε) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact Θ.continuous.congr fun ζ => (exv_of Θ ζ.2).symm

/-- `Door.On` without the branch. -/
structure OnE (Θ : Th c ε) (K : Set ℂ) (o ρ : ℝ) : Prop where
  inj : Function.Injective Θ
  diff : DifferentiableOn ℂ (exv Θ) (upS c ε)
  wall : ∀ x : {x : ℝ // |x + c| < 2 * (ε : ℝ)}, exv Θ (x : ℝ) ∈ K
  room : ∀ ζ : {ζ : lowS c ε // 0 < (ζ : ℂ).im}, Θ ζ ∉ K ∧ 0 < (Θ ζ).im ∧ ‖Θ ζ - o‖ < ρ

theorem real_low {x : ℝ} (h : |x + c| < 2 * (ε : ℝ)) : (x : ℂ) ∈ lowS c ε := by
  refine ⟨by simp, ?_⟩
  rw [← Complex.ofReal_add, Complex.norm_real]; exact h

/-- The branch exists. -/
theorem on_iff (h0 : 0 < ε) (Θ : Th c ε) {K : Set ℂ} {o ρ : ℝ} : (∃ α, (drs Θ α).On K o ρ) ↔ OnE Θ K o ρ := by
  constructor
  · rintro ⟨α, h⟩
    refine ⟨fun ζ ζ' e => Subtype.ext (h.inj ζ.2 ζ'.2 ?_), up_points c ε ▸ h.diff, fun x => h.wall x x.2, fun ζ => ?_⟩
    · show exv Θ ζ = exv Θ ζ'
      rw [exv_of Θ ζ.2, exv_of Θ ζ'.2]; exact e
    · have := h.room ζ ζ.1.2 ζ.2
      rwa [show (drs Θ α).Θ (ζ : ℂ) = Θ ζ from exv_of Θ ζ.1.2] at this
  · intro h
    have hi : InjOn (exv Θ) (lowS c ε) := fun ζ hζ ζ' hζ' e => by
      rw [exv_of Θ hζ, exv_of Θ hζ'] at e
      exact congrArg Subtype.val (h.inj e)
    have hε : (0 : ℝ) < ε := by exact_mod_cast h0
    have hne : ∀ z ∈ upS c ε, deriv (exv Θ) z ≠ 0 := fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn (up_open c ε) h.diff (hi.mono up_low) hz
    have hconv : Convex ℝ (upS c ε) := by
      have : upS c ε = {ζ : ℂ | 0 < ζ.im} ∩ ball (-((c : ℝ) : ℂ)) (2 * (ε : ℝ)) := by
        ext ζ; simp only [upS, mem_ofPred_eq, mem_inter_iff, mem_ball, dist_eq_norm, sub_neg_eq_add]
      rw [this]; exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    have hnon : (upS c ε).Nonempty := ⟨-((c : ℝ) : ℂ) + ((ε : ℝ) : ℂ) * Complex.I, by simpa using hε, by
      simp [abs_of_pos hε]; linarith⟩
    obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex hconv (up_open c ε) hnon (h.diff.deriv (up_open c ε)).continuousOn hne
    refine ⟨fun z => (ℓ z).im, h0, exv_cont Θ, hi, ?_, ?_, fun x hx => h.wall ⟨x, hx⟩, fun ζ h3 h4 => ?_⟩
    · rw [show points (halfDisc (drs Θ _).c (2 * ((drs Θ _).ε : ℝ))) = upS c ε from up_points c ε]; exact h.diff
    · rw [show points (halfDisc (drs Θ _).c (2 * ((drs Θ _).ε : ℝ))) = upS c ε from up_points c ε]
      refine ⟨Complex.continuous_im.comp_continuousOn h1, fun z hz => ⟨hne z hz, ?_⟩⟩
      show deriv (exv Θ) z = _
      rw [show (drs Θ fun z => (ℓ z).im).Θ = exv Θ from rfl, ← h2 z hz, Complex.norm_exp]
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      exact congrArg Complex.exp (Complex.re_add_im (ℓ z)).symm
    · have := h.room ⟨⟨ζ, h3⟩, h4⟩
      rwa [← exv_of Θ h3] at this

theorem diff_closed : IsClosed {Θ : Th c ε | DifferentiableOn ℂ (exv Θ) (upS c ε)} := by
  apply isClosed_of_closure_subset
  intro f h
  let S := {g : Th c ε | DifferentiableOn ℂ (exv g) (upS c ε)}
  have : (𝓝[S] f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h
  have ht : TendstoLocallyUniformlyOn exv (exv f) (𝓝[S] f) (lowS c ε) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : ∀ g : Th c ε, (exv g ∘ ((↑) : lowS c ε → ℂ)) = g := fun g => funext fun ζ => exv_of g ζ.2
    have h2 : TendstoLocallyUniformly (fun (g : Th c ε) (ζ : lowS c ε) => g ζ) f (𝓝[S] f) := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (show Tendsto id (𝓝[S] f) (𝓝 f) from tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [e]
    exact h2.congr fun g ζ => (exv_of g ζ.2).symm
  exact (ht.mono up_low).differentiableOn eventually_mem_nhdsWithin (up_open c ε)

theorem sigma_of_locallyClosed {T : Type} [TopologicalSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] {S : Set T} (h : IsLocallyClosed S) :
    SigmaCompactSpace S :=
  have := h.locallyCompactSpace
  sigmaCompactSpace_of_locallyCompact_secondCountable

instance pos_sigma : SigmaCompactSpace {ζ : lowS c ε // 0 < (ζ : ℂ).im} :=
  sigma_of_locallyClosed (S := {ζ : lowS c ε | 0 < (ζ : ℂ).im}) (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).isLocallyClosed

instance pair_sigma : SigmaCompactSpace {q : lowS c ε × lowS c ε // q.1 ≠ q.2} :=
  sigma_of_locallyClosed (S := {q : lowS c ε × lowS c ε | q.1 ≠ q.2}) (isOpen_ne_fun continuous_fst continuous_snd).isLocallyClosed

variable {Ω : Type} [MeasurableSpace Ω]

theorem pt_cont : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

theorem th_ev {Θ : Ω → Th c ε} (hΘ : Measurable Θ) (ζ : lowS c ε) : Measurable fun ω => Θ ω ζ := ContinuousMap.measurable_iff_eval.1 hΘ ζ

theorem mem_wall {M : Curve} {o ρ : ℝ} {ζ : ℂ} : ζ ∈ wallOf M o ρ ↔ dist ζ o - ρ ≤ 0 ∧ trd id M (pt ζ) ≤ 0 := by
  rw [trd_le continuous_id, image_id, sub_nonpos]; rfl

/-- **`OnE` is an event.** -/
theorem OnE_meas {Θ : Ω → Th c ε} (hΘ : Measurable Θ) {W : Ω → Curve} (hW : Measurable W) (o ρ : ℝ) : MeasurableSet {ω | OnE (Θ ω) (wallOf (W ω) o ρ) o ρ} := by
  let R := {x : ℝ // |x + c| < 2 * (ε : ℝ)}
  have e : {ω | OnE (Θ ω) (wallOf (W ω) o ρ) o ρ} =
      ({ω | ∀ q : {q : lowS c ε × lowS c ε // q.1 ≠ q.2}, 0 < dist (Θ ω q.1.1) (Θ ω q.1.2)} ∩ {ω | DifferentiableOn ℂ (exv (Θ ω)) (upS c ε)}) ∩
      (({ω | ∀ x : R, dist (Θ ω ⟨(x : ℝ), real_low x.2⟩) o - ρ ≤ 0} ∩ {ω | ∀ x : R, trd id (W ω) (pt (Θ ω ⟨(x : ℝ), real_low x.2⟩)) ≤ 0}) ∩
      ({ω | ∀ ζ : {ζ : lowS c ε // 0 < (ζ : ℂ).im}, 0 < trd id (W ω) (pt (Θ ω ζ))} ∩
      ({ω | ∀ ζ : {ζ : lowS c ε // 0 < (ζ : ℂ).im}, 0 < (Θ ω ζ).im} ∩ {ω | ∀ ζ : {ζ : lowS c ε // 0 < (ζ : ℂ).im}, 0 < ρ - ‖Θ ω ζ - o‖}))) := by
    ext ω
    constructor
    · intro h
      refine ⟨⟨fun q => dist_pos.2 (h.inj.ne q.2), h.diff⟩, ⟨fun x => ?_, fun x => ?_⟩, fun ζ => ?_, fun ζ => (h.room ζ).2.1, fun ζ => sub_pos.2 (h.room ζ).2.2⟩
      · have := h.wall x
        rw [exv_of _ (real_low x.2)] at this
        exact (mem_wall.1 this).1
      · have := h.wall x
        rw [exv_of _ (real_low x.2)] at this
        exact (mem_wall.1 this).2
      · refine lt_of_not_ge fun h1 => (h.room ζ).1 (mem_wall.2 ⟨?_, h1⟩)
        rw [dist_eq_norm]; exact (sub_neg.2 (h.room ζ).2.2).le
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
      refine ⟨fun ζ ζ' e => by_contra fun hne => (h1 ⟨(ζ, ζ'), hne⟩).ne' (dist_eq_zero.2 e), h2, fun x => ?_, fun ζ => ⟨fun h => ?_, h6 ζ, sub_pos.1 (h7 ζ)⟩⟩
      · rw [exv_of _ (real_low x.2)]; exact mem_wall.2 ⟨h3 x, h4 x⟩
      · exact (h5 ζ).not_ge (mem_wall.1 h).2
  have r1 : ∀ ω, Continuous fun x : R => Θ ω ⟨(x : ℝ), real_low x.2⟩ := fun ω =>
    (Θ ω).continuous.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _)
  have r2 : ∀ ω, Continuous fun ζ : {ζ : lowS c ε // 0 < (ζ : ℂ).im} => Θ ω ζ := fun ω => (Θ ω).continuous.comp continuous_subtype_val
  rw [e]
  refine .inter (.inter ?_ (diff_closed.measurableSet.preimage hΘ)) (.inter (.inter ?_ ?_) (.inter ?_ (.inter ?_ ?_)))
  · exact all_pos (fun ω => ((Θ ω).continuous.comp (continuous_fst.comp continuous_subtype_val)).dist ((Θ ω).continuous.comp (continuous_snd.comp continuous_subtype_val)))
      fun q => (th_ev hΘ _).dist (th_ev hΘ _)
  · exact all_le (fun ω => ((r1 ω).dist continuous_const).sub continuous_const) fun x => ((th_ev hΘ _).dist measurable_const).sub measurable_const
  · exact all_le (fun ω => (trd_cont _ _).comp (pt_cont.comp (r1 ω))) fun x => trd_meas continuous_id hW (pt_cont.measurable.comp (th_ev hΘ _))
  · exact all_pos (fun ω => (trd_cont _ _).comp (pt_cont.comp (r2 ω))) fun x => trd_meas continuous_id hW (pt_cont.measurable.comp (th_ev hΘ _))
  · exact all_pos (fun ω => Complex.continuous_im.comp (r2 ω)) fun x => Complex.measurable_im.comp (th_ev hΘ _)
  · exact all_pos (fun ω => continuous_const.sub ((r2 ω).sub continuous_const).norm) fun x => measurable_const.sub ((th_ev hΘ _).sub measurable_const).norm

end IGBlueprint.Lib.N79_1FedBev
