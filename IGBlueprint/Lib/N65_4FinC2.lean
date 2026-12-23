import IGBlueprint.Lib.N65_4FinC1
import IGBlueprint.Lib.N65_4FinPAsm

/-!
# Node 65.4, `ContactStep`: before the joint

`trk_quot`: the change of time between two images of one curve, with its value. `trk_strand`: a clock of the path of a strand along a curve which shares a piece with the image.
`new_stage`: at a real point of the new part of the bank there is a stage `StageAt`: the walk in the witness of 65.1, on the side opposite to the fusion, with `m` whole turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_1Fin (body)
open IGBlueprint.Fusion (rootedArm forwardGap beforeFoot)
open IGBlueprint.Lib.N65_2Fin (upp)
open IGBlueprint.Lib.N65_3Fin (orient_orient root_arm upp_cont)
open IGBlueprint.Lib.N67_1Fin (Pic)

/-- **The change of time between two images of one curve**, with its value. -/
theorem trk_quot {F : SphereMap} {c X Y : Curve} {a b a' b' a'' b'' : ℝ} {χ κ : ℝ → ℝ} (h : Trk F c a b X a' b' χ) (h' : Trk F c a b Y a'' b'' κ) :
    ∃ ρ, Trk id Y a'' b'' X a' b' ρ ∧ ∀ t ∈ Icc a b, ρ (κ t) = χ t := by
  have hex : ∀ r ∈ Icc a'' b'', ∃ t ∈ Icc a b, κ t = r := fun r hr => h'.surj hr
  choose! ψ h1 h2 using hex
  have hm : StrictMonoOn ψ (Icc a'' b'') := fun x hx y hy hxy => (h'.lt_iff (h1 x hx) (h1 y hy)).1 (by rw [h2 x hx, h2 y hy]; exact hxy)
  have e0 : ∀ t ∈ Icc a b, ψ (κ t) = t := fun t ht => h'.mono.injOn (h1 _ (h'.maps ht)) ht (h2 _ (h'.maps ht))
  have h3 : Icc a'' b'' ⊆ κ '' Icc a b := fun r hr => ⟨ψ r, h1 r hr, h2 r hr⟩
  have mL : a'' ∈ Icc a'' b'' := ⟨le_rfl, h'.lt'.le⟩
  have mR : b'' ∈ Icc a'' b'' := ⟨h'.lt'.le, le_rfl⟩
  refine ⟨χ ∘ ψ, ⟨h'.lt', h'.hu', h'.hv', h.hu', h.hv', h.cont.comp ?_ h1, fun x hx y hy hxy => h.mono (h1 x hx) (h1 y hy) (hm hx hy hxy), ?_, ?_, fun r hr => ?_⟩,
    fun t ht => by rw [Function.comp, e0 t ht]⟩
  · refine continuousOn_iff_isClosed.2 fun T hT => ⟨κ '' (Icc a b ∩ T), ((isCompact_Icc.inter_right hT).image_of_continuousOn
      (h'.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext r
    constructor
    · rintro ⟨h3, hr⟩
      exact ⟨⟨ψ r, ⟨h1 r hr, h3⟩, h2 r hr⟩, hr⟩
    · rintro ⟨⟨t, ⟨ht, htT⟩, rfl⟩, hr⟩
      exact ⟨by show ψ (κ t) ∈ T; rwa [e0 t ht], hr⟩
  · rw [Function.comp, ← h'.left, e0 _ h'.mL, h.left]
  · rw [Function.comp, ← h'.right, e0 _ h'.mR, h.right]
  · rw [Function.comp, h.run _ (h1 r hr), ← h'.run _ (h1 r hr), h2 r hr]; rfl

/-- **The clock of a strand** along a curve `Y` which shares a piece with the image `W` of the strand. -/
theorem trk_strand {G : SphereMap} {P W Y : Curve} {T T' p q p' q' t : ℝ} {ζ ρ : ℝ → ℝ} (h : Trk G P 0 1 W T T' ζ) (h' : Trk id W p q Y p' q' ρ)
    (ht : t ∈ Ioo T T') (ht' : t ∈ Ioo p q) : ∃ a b a' b' ψ, Trk G P a b Y a' b' ψ ∧ ρ t ∈ Ioo a' b' := by
  have h1 : max T p < t := max_lt ht.1 ht'.1
  have h2 : t < min T' q := lt_min ht.2 ht'.2
  have m1 : max T p ∈ Icc T T' := ⟨le_max_left _ _, (h1.trans ht.2).le⟩
  have m2 : min T' q ∈ Icc T T' := ⟨(ht.1.trans h2).le, min_le_left _ _⟩
  have n1 : max T p ∈ Icc p q := ⟨le_max_right _ _, (h1.trans ht'.2).le⟩
  have n2 : min T' q ∈ Icc p q := ⟨(ht'.1.trans h2).le, min_le_right _ _⟩
  obtain ⟨a, ha, e1⟩ := h.surj m1
  obtain ⟨b, hb, e2⟩ := h.surj m2
  have k1 := h.sub ha hb ((h.lt_iff ha hb).1 (by rw [e1, e2]; exact h1.trans h2))
  rw [e1, e2] at k1
  exact ⟨a, b, _, _, _, k1.comp (h'.sub n1 n2 (h1.trans h2)), (h'.lt_iff n1 (Ioo_subset_Icc_self ht')).2 h1, (h'.lt_iff (Ioo_subset_Icc_self ht') n2).2 h2⟩

/-- There is a flow stage near the time `t`, at which `Y` is the real point `y`. -/
def HasStage (E : Set (Word × (Stage × HField))) (k : ℝ) (s σ : Side) (g : HField) (Y : Curve) (t y : ℝ) : Prop :=
  ∃ (m : ℕ) (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) (v r ε : ℝ) (κ : ℝ → ℝ), StageAt E k (turnAngle s σ m) g Y σ t y w X G f θ v r ε κ

/-- The turned strands behind the cuts lie in `E`. -/
def Launched (E : Set (Word × (Stage × HField))) (d : Fusion) (D : Set BoundaryTurn) : Prop :=
  ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ τ ∈ D, ∀ (s σ : Side) (m : ℕ) (i : BoundaryTurn),
    LaunchAt (dual d.K) (turnAngle s σ m) E (Outward.atStage (dual d.K) ((c.slit d.K d.w d.g).stepMean (dual d.K))
      [N47_3Fin.shiftT (c.slit d.K d.w d.g).log τ, i] (c.slit d.K d.w d.g).state.h 1)

/-- The strand in the witness of 65.1 runs. -/
theorem witness_runs {d : Fusion} {e : Side} {t v : ℝ} {c : Candidate} {ct : BoundaryTurn} {m : ℕ} (hk : flowing (dual d.K)) (hw : 0 < (rootedArm d e).number t)
    (h : body d e t c ct 1 2 v) (hm : (m : ℝ) = 1 + ⌊(rootedArm d e).number t⌋) :
    (Outward.atStage (dual d.K) ((c.slit d.K d.w d.g).stepMean (dual d.K)) [ct, foreverTurn (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m) (Fusion.side d)]
      (c.slit d.K d.w d.g).state.h 1).state.runs (dual d.K) (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m) := by
  obtain ⟨m', hm', -, ha⟩ := gap_turn d e hw (N28_4Fin.chi_pos' hk).ne'
  obtain rfl : m' = m := by exact_mod_cast hm'.trans hm.symm
  unfold body at h
  dsimp only at h
  rw [ha] at h
  exact h.2.2.2.2.2.2.2.2.1

/-- **A real point of the new part.** `φ` is the clock of the image, `χ` the clock of the bank along the rooted bank. -/
theorem new_stage {C : Set Sample} {E : Set (Word × (Stage × HField))} {d : Fusion} {D : Set BoundaryTurn} (H : LapData C d D) (hE : Launched E d D) (s : Side)
    {φ χ : ℝ → ℝ} {p t y : ℝ} (hφ : Pic (coverOut d.u) (joined d s) φ) (hφs : StrictMonoOn φ (Icc 0 1))
    (k1 : Trk (upp d) (rootedArm d ((Fusion.side d).orient s)) 0 (beforeFoot d ((Fusion.side d).orient s)) (joined d s) 0 p χ)
    (ht : t ∈ Ioo 0 (beforeFoot d ((Fusion.side d).orient s))) (hy : coverOut d.u (upp d ((rootedArm d ((Fusion.side d).orient s)).run t)) = realPt y) :
    HasStage E (dual d.K) s (Fusion.side d).opp (centeredOut (dual d.K) d.g) (parentArm d s) (φ (χ t)) y := by
  have h := H.facts
  obtain ⟨hJ, -, -, -, -⟩ := joined_bank h.pos h.glue h.rooted s
  have hJ0 := bank_ne h.pos h.glue h.rooted s
  have hJc := out_joined h.pos h.glue h.rooted s
  set e := (Fusion.side d).orient s with he
  have hes : (Fusion.side d).orient e = s := orient_orient _ _
  have hrun : (joined d s).run (χ t) = upp d ((rootedArm d e).run t) := k1.run t (Ioo_subset_Icc_self ht)
  obtain ⟨hB, hw, -⟩ := new_contact h H.sheets.1 H.fronts e ht (by rw [hy]; exact real_not_half y)
  obtain ⟨hg, -, c, hc, hb, τ, hτ, v, hbody⟩ := H.wit e t hB ⟨y, hy.symm⟩
  have hav : c.available d.K d.w d.g := by obtain ⟨T, -, hrep⟩ := id hb; exact hrep.1
  obtain ⟨hc1, hc2⟩ := H.charts c hc hav τ hτ
  obtain ⟨m, hm, hm0, f, θ, q, κ, HS, hF, w1, w2, hoffS, hCv, hnq, hv, hvm, a, ha, l, hl, p', hp', q', hq', hsub⟩ :=
    witness_flow H.hk (outward_eq (H.valid c hc).1 (H.valid c hc).2.1) (H.ready c hc hav τ hτ) hc1 hc2 hw hg hbody hy
  have hr := witness_runs H.hk hw hbody hm
  have hself := hE c hc hav τ hτ ((Fusion.side d).orient e) (Fusion.side d).opp m (foreverTurn (turnAngle ((Fusion.side d).orient e) (Fusion.side d).opp m) (Fusion.side d)) hr
  rw [hes] at HS hF hsub hself hCv hvm
  have hgeo := HS.fit.geo
  have hFc : ContinuousOn (translate ((N47_2Fin.Pie.root c : ℝ) : ℂ) ∘ ((c.slit d.K d.w d.g).state.chart ∘ _)) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hgeo.cont
  have hreg := hF.test.reg
  -- the clocks
  have haI : a ∈ Icc 0 (beforeFoot d e) := ⟨ha.1, ha.2.le.trans ht.2.le⟩
  have hlI : l ∈ Icc 0 (beforeFoot d e) := ⟨ht.1.le.trans hl.1.le, hl.2⟩
  have htI : t ∈ Icc 0 (beforeFoot d e) := Ioo_subset_Icc_self ht
  rw [trk_map_part k1 ((upp_cont h.glue).mono (root_arm h.rooted e).2.2.2) haI hlI (ha.2.trans hl.1).le] at hsub
  have hal := (k1.lt_iff haI hlI).2 (ha.2.trans hl.1)
  obtain ⟨ξ, hξ⟩ := cover_trk h.pos hJ hJ0 hJc hF.simple (k1.mem haI).1 hal (k1.mem hlI).2 hp'.1 hq'.1 hq'.2 hsub.symm
  have hTI : χ t ∈ Ioo (χ a) (χ l) := ⟨(k1.lt_iff haI htI).2 ha.2, (k1.lt_iff htI hlI).2 hl.1⟩
  have hvI := hξ.mapsO hTI
  obtain ⟨ρ, hρ, hρe⟩ := trk_quot (pic_trk hφ hφs (k1.mem haI).1 hal (k1.mem hlI).2) hξ
  obtain ⟨ζ, hζ⟩ := Trk.of_map (reg_simple hreg hF.test.life) (hFc.mono (N4_1.trace_path_subset hreg.gen)) hF.inj
  obtain ⟨a₁, b₁, a₂, b₂, ψ, hψ, hψI⟩ := trk_strand hζ hρ ⟨hp'.1.trans_lt hvI.1, hvI.2.trans_le hq'.2⟩ hvI
  rw [hρe _ (Ioo_subset_Icc_self hTI)] at hψI
  have hfld : coordField hWin f θ (chi (dual d.K)) (shift (centeredOut (dual d.K) d.g) (turnAngle s (Fusion.side d).opp m * chi (dual d.K))) =
      shift (coordField hWin f θ (chi (dual d.K)) (centeredOut (dual d.K) d.g)) (turnAngle s (Fusion.side d).opp m * chi (dual d.K)) :=
    N42_1Fin.Conf.pull_shift ⟨HS.plate.hol, HS.plate.inj, HS.plate.up⟩ (continuousOn_const.mul HS.plate.lift.1) _ _
  have hYy : (parentArm d s).run (φ (χ t)) = realPt y := (hφ.run _ (k1.mem htI)).trans (by rw [hrun]; exact hy)
  obtain ⟨r₁, ε, κ', hst⟩ := stage_at (E := E) (φ := turnAngle s (Fusion.side d).opp m) (g := centeredOut (dual d.K) d.g) (by
      rw [hfld, ← HS.fld]; exact hself) HS.plate hF.test (Hull.of_geo hgeo) HS.eq hF.inj hCv hnq hv
    (by rw [N42_1Fin.turnW_marks]; exact hvm) hψ hψI hYy
  exact ⟨m, _, _, _, _, _, _, _, _, _, hst⟩

end IGBlueprint.Lib.N65_4Fin
