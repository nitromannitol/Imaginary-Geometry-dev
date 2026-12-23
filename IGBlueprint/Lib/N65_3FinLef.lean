import IGBlueprint.Lib.N65_3FinRul
import IGBlueprint.Lib.N62_8Fin

/-!
# Node 65.3: the crossing at the new birth lift, from a held stage

At `rPlus` the ray which comes along the new opposite part touches a forward wall, the old matching bank at its first visit of the point. In the
domain left by the past shortly before the fusion the opposite bank is a walk, and one held stage of this walk runs through the visit.
`Received d Y`: the held stage `Y` is carried by a receiver at the point; it arrives along a listed ray and goes on along the old opposite bank.
`crosses_left`: then the listed ray crosses the point, by 62.8 (proved, `N62_8Fin.n62_8`). `BirthStep` is what remains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1)

local notation "I" => unitInterval

/-- **Two paths of one curve have a clock.** -/
theorem fun_match {G₁ G₂ : ℝ → Sph} (h1 : ContinuousOn G₁ I) (h2 : ContinuousOn G₂ I) (h : Curve.ofFun G₁ = Curve.ofFun G₂)
    (hne : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, G₂ c ≠ G₂ a) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ I ∧ MonotoneOn ρ I ∧ MapsTo ρ I I ∧ ρ 0 = 0 ∧ ∀ s ∈ I, G₂ (ρ s) = G₁ s := by
  obtain ⟨κ, hκ⟩ := exists_clocked h1
  obtain ⟨ν, hν⟩ := exists_clocked h2
  have hν' : StrictMonoOn ν I := hν.strict fun a b ha hab hb => hne a b ha hab hb
  have hex : ∀ x ∈ I, ∃ y ∈ I, ν y = κ x := fun x hx => hν.surj (hκ.maps hx)
  choose! ρ ρm ρe using hex
  refine ⟨ρ, ?_, fun x hx y hy hxy => (hν'.le_iff_le (ρm x hx) (ρm y hy)).1 (by rw [ρe x hx, ρe y hy]; exact hκ.mono hx hy hxy), ρm,
    hν'.injOn (ρm 0 mem0) mem0 (by rw [ρe 0 mem0, hκ.zero, hν.zero]), fun x hx => by
      rw [← hν.run _ (ρm x hx), ρe x hx, ← h]; exact hκ.run x hx⟩
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  have hcl : IsClosed (ν '' (I ∩ C)) := ((isCompact_Icc.inter_right hC).image_of_continuousOn (hν.cont.mono inter_subset_left)).isClosed
  obtain ⟨Z, hZ, hZ'⟩ := continuousOn_iff_isClosed.1 hκ.cont _ hcl
  refine ⟨Z, hZ, ?_⟩
  rw [← hZ']
  ext r; constructor
  · rintro ⟨hr1, hr2⟩
    exact ⟨⟨ρ r, ⟨ρm r hr2, hr1⟩, ρe r hr2⟩, hr2⟩
  · rintro ⟨⟨y, hy, hye⟩, hr2⟩
    refine ⟨?_, hr2⟩
    have : y = ρ r := hν'.injOn hy.1 (ρm r hr2) (by rw [hye, ρe r hr2])
    rw [mem_preimage, ← this]; exact hy.2

/-- **The held stage at the new birth lift.** The wall is the listed ray `i`. The stage comes along the listed ray `j`, which follows the new opposite
part into the point, and it goes on along the old opposite bank. -/
def Received (d : Fusion) (Y : HeldStage) : Prop :=
  ∃ (i : ℕ) (s : Side) (j : ℕ) (R : Receiver) (q t β : ℝ), planeList i ∈ H ∧ planeList j ∈ H ∧ -2 < q ∧ R.meets (lray d s i) Y.w q ∧
    R.transports (dual d.K) (col d .left).θ (originalField d) Y ∧ t ∈ Ioo (0 : ℝ) 1 ∧ Y.X.path.run t ∈ realPt '' R.base ∧
    (lray d (col d .left) j).localArc β ∧ R.F (Y.X.path.run t) = pt ((lray d (col d .left) j).pos β) ∧
    Comes (lray d (col d .left) j) (coverOut d.u ∘ (newPart d .left).run) β ∧
    (∃ s' ∈ Ico (0 : ℝ) t, ∃ v ∈ (lray d (col d .left) j).I, v < β ∧ (Y.X.path.part s' t).trace ⊆ R.rim ∧
      (Y.X.path.part s' t).map R.F = (lray d (col d .left) j).piece v β) ∧
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 r) ∧ MonotoneOn μ (Icc 0 r) ∧ μ 0 = t ∧
      ∀ z ∈ Icc 0 r, R.F (Y.X.path.run (μ z)) = coverOut d.u ((rest d .left).run z)

/-- **A held stage runs through the new birth lift**, almost surely. The stages are chosen before the sample. -/
def BirthStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∃ Y : ℕ → HField → HeldStage, (∀ n, heldLaw (dual K) (w.outerSteps K).law (Y n)) ∧ ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → ∃ n, Received d (Y n (originalField d))

/-- **62.8 for the listed rays of the half-plane.** -/
theorem hold_ae {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) {Y : HField → HeldStage} (hY : heldLaw (dual K) (w.outerSteps K).law Y) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ (i : ℕ) (s : Side) (j : ℕ) (s' : Side), planeList i ∈ H → planeList j ∈ H → ∀ (R : Receiver) (q : ℝ), -2 < q →
        R.meets (lray d s i) (Y (originalField d)).w q → R.transports (dual K) s'.θ (originalField d) (Y (originalField d)) →
          ∀ t ∈ Ioo (0 : ℝ) 1, (Y (originalField d)).X.path.run t ∈ realPt '' R.base → ∀ v ∈ (lray d s' j).I, (lray d s' j).localArc v →
            R.F ((Y (originalField d)).X.path.run t) = pt ((lray d s' j).pos v) → R.continues (Y (originalField d)).X.path (lray d s' j) t v := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hS : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => planeList (n i.1)) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (planeList (n i.1)) h :=
    ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hn).2.2.2.2 i.1⟩
  have h4 := N62_8Fin.n62_8 _ _ _ _ _ _ _ _ hS hY
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g hg
  intro d i s j s' hi hj R q hq hm ht t ht1 hx v hv hl he
  have h5 := hg (i, s) (j, s')
  rw [hn' i hi, hn' j hj] at h5
  exact (h5 R q hq hm ht t ht1 hx).2 v hv hl he

/-- A path is not constant on an interval. -/
theorem path_moves {b : Passage} (hb : IsPath b) {u y : ℝ} (hu : u ∈ b.I) (hy : y ∈ b.I) (huy : u < y) :
    ∀ x z, 0 ≤ x → x < z → z ≤ 1 → ∃ c ∈ Icc x z, pt (b.pos (u + (y - u) * c)) ≠ pt (b.pos (u + (y - u) * x)) := by
  intro x z hx hxz hz
  have hd : 0 < y - u := by linarith
  have hm : u + (y - u) * x ∈ b.I := hb.ord.out hu hy (N47_2Fin.aff_mem huy.le ⟨hx, hxz.le.trans hz⟩)
  obtain ⟨δ, hδ, hI, hc, hinj, -⟩ := hb.arc _ hm
  refine ⟨min z (x + δ / (y - u)), ⟨le_min hxz.le (by have := div_pos hδ hd; linarith), min_le_left _ _⟩, fun e => ?_⟩
  have h1 : x < min z (x + δ / (y - u)) := lt_min hxz (by have := div_pos hδ hd; linarith)
  have h2 : (y - u) * (min z (x + δ / (y - u)) - x) ≤ δ := by
    calc (y - u) * (min z (x + δ / (y - u)) - x) ≤ (y - u) * (δ / (y - u)) :=
          mul_le_mul_of_nonneg_left (by linarith [min_le_right z (x + δ / (y - u))]) hd.le
      _ = δ := mul_div_cancel₀ _ hd.ne'
  have h3 : 0 < (y - u) * (min z (x + δ / (y - u)) - x) := mul_pos hd (by linarith)
  have h4 := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective e)
  linarith

/-- **The crossing at the new birth lift, from the held stage.** -/
theorem crossLeft_of (hB : BirthStep) : CrossStep .left := by
  intro K w u hK hw hu
  obtain ⟨Y, hY, hB⟩ := hB K w u hK hw hu
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hP : ∀ᵐ g ∂w.field K, ∀ j, ∀ s : Side, planeList j ∈ H → IsPath (lray (fusedAt K w g u) s j) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
    by_cases hj : planeList j ∈ H
    · have h1 := N43_2Fin.ae_fine_half (θ := s.θ) hk (N47_2Fin.outerSteps_valid K w) hj
      rw [← N56_9Fin.out_law] at h1
      exact (ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h1).mono fun g hg _ => N28_2Fin.Fine.isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0) hg
    · exact ae_of_all _ fun g h => absurd h hj
  filter_upwards [hB, ae_all_iff.2 fun n => hold_ae u hK (hY n), hP] with g h1 h2 h3
  intro d h hF hin
  have hu' : d.u ∈ H := hu
  obtain ⟨m, i, s, j, R, q, t, β, hi, hj, hq, hm, ht, ht1, hx, hl, he, hC, ⟨s', hs', v, hv, hvβ, htr, hpc⟩, r, hr, μ, m1, m2, m3, m4⟩ := h1 h hF hin
  set C := lray d (col d .left) j with hCd
  set X := (Y m (originalField d)).X.path with hX
  have pC : IsPath C := h3 j _ hj
  have hβ : β ∈ C.I := N63_2Fin.mem_time hl
  obtain ⟨r₁, hr₁, y, hy, hβy, htr', hpc'⟩ := h2 m i s j _ hi hj R q hq hm ht t ht1 hx β hβ hl he s' hs' v hv hvβ htr hpc
  have hd : 0 < r₁ - t := by linarith [hr₁.1]
  have hRF : ContinuousOn R.F R.rim := hm.2.2.1
  have hmX : ∀ c ∈ I, X.run (t + (r₁ - t) * c) ∈ (X.part t r₁).trace := fun c hc => by
    rw [N60_4Fin.part_tr X ht1.1.le hr₁.1.le hr₁.2.le]
    exact ⟨_, N47_2Fin.aff_mem hr₁.1.le hc, rfl⟩
  have hG1 : ContinuousOn (fun c => R.F (X.run (t + (r₁ - t) * c))) I :=
    ContinuousOn.comp (g := R.F) hRF ((run_cont X).comp (by fun_prop)).continuousOn fun c hc => htr' (hmX c hc)
  have hCc : ContinuousOn C.pos (Icc β y) := pC.contIcc hβ hy
  have hG2 : ContinuousOn (fun c => pt (C.pos (β + (y - β) * c))) I :=
    OnePoint.continuous_coe.comp_continuousOn (hCc.comp (by fun_prop) fun c hc => N47_2Fin.aff_mem hβy.le hc)
  have hE : (Curve.ofFun fun c => R.F (X.run (t + (r₁ - t) * c))) = Curve.ofFun fun c => pt (C.pos (β + (y - β) * c)) :=
    (N47_2Fin.map_ofFun (F := fun c => X.run (t + (r₁ - t) * c)) ((run_cont X).comp (by fun_prop)).continuousOn
      (hRF.mono (by rintro _ ⟨c, hc, rfl⟩; exact htr' (hmX c hc)))).symm.trans hpc'
  obtain ⟨ρ, ρc, ρm, ρi, ρ0, ρe⟩ := fun_match hG1 hG2 hE (path_moves pC hβ hy hβy)
  obtain ⟨r₂, hr₂, hinj⟩ := (hF .left).inj
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1.le⟩
  obtain ⟨r₃, hr₃, hr₃'⟩ : ∃ r₃ ∈ Ioc 0 (min r r₂), μ r₃ ≤ r₁ := by
    have h5 := (m1 0 h0).preimage_mem_nhdsWithin (Iio_mem_nhds (show μ 0 < r₁ by rw [m3]; exact hr₁.1))
    obtain ⟨δ, hδ, h6⟩ := Metric.mem_nhdsWithin_iff.1 h5
    have h7 : 0 < min (min r r₂) (δ / 2) := lt_min (lt_min hr.1 hr₂.1) (by linarith)
    refine ⟨min (min r r₂) (δ / 2), ⟨h7, min_le_left _ _⟩, le_of_lt (h6 ⟨?_, h7.le, (min_le_left _ _).trans (min_le_left _ _)⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h7]
    linarith [min_le_right (min r r₂) (δ / 2)]
  have hs3 : Icc 0 r₃ ⊆ Icc 0 r := Icc_subset_Icc_right (hr₃.2.trans (min_le_left _ _))
  have hs4 : Icc 0 r₃ ⊆ Icc 0 r₂ := Icc_subset_Icc_right (hr₃.2.trans (min_le_right _ _))
  have hμ : ∀ z ∈ Icc 0 r₃, μ z ∈ Icc t r₁ := fun z hz => ⟨m3 ▸ m2 h0 (hs3 hz) hz.1, (m2 (hs3 hz) (hs3 ⟨hr₃.1.le, le_rfl⟩) hz.2).trans hr₃'⟩
  let φ : ℝ → ℝ := fun z => (μ z - t) / (r₁ - t)
  have hφ : MapsTo φ (Icc 0 r₃) I := fun z hz => ⟨div_nonneg (by linarith [(hμ z hz).1]) hd.le, (div_le_one hd).2 (by linarith [(hμ z hz).2])⟩
  have key : ∀ z ∈ Icc 0 r₃, pt (C.pos (β + (y - β) * ρ (φ z))) = coverOut d.u ((rest d .left).run z) := fun z hz => by
    have h8 := ρe (φ z) (hφ hz)
    simp only [φ] at h8 ⊢
    rw [h8, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact m4 z (hs3 hz)
  have hdy : 0 < y - β := by linarith
  have hmono : MonotoneOn (fun z => β + (y - β) * ρ (φ z)) (Icc 0 r₃) := fun a ha b hb hab => by
    have h9 := ρm (hφ ha) (hφ hb) (div_le_div_of_nonneg_right (sub_le_sub_right (m2 (hs3 ha) (hs3 hb) hab) t) hd.le)
    have := mul_le_mul_of_nonneg_left h9 hdy.le
    dsimp only; linarith
  refine crosses_of hu' (hF .left) hj hl hC ⟨r₃, ⟨hr₃.1, (hr₃.2.trans (min_le_right _ _)).trans hr₂.2.le⟩, fun z => β + (y - β) * ρ (φ z), ?_, ?_, ?_, key⟩
  · exact continuousOn_const.add (continuousOn_const.mul (ρc.comp (((m1.mono hs3).sub continuousOn_const).div_const _) hφ))
  · intro a ha b hb hab
    refine lt_of_le_of_ne (hmono ha hb hab.le) fun e => hab.ne (hinj (hs4 ha) (hs4 hb) ?_)
    show coverOut d.u ((rest d .left).run a) = coverOut d.u ((rest d .left).run b)
    rw [← key a ha, ← key b hb]; exact congrArg (fun x => pt (C.pos x)) e
  · show β + (y - β) * ρ ((μ 0 - t) / (r₁ - t)) = β
    rw [m3, sub_self, zero_div, ρ0, mul_zero, add_zero]

end IGBlueprint.Lib.N65_3Fin
