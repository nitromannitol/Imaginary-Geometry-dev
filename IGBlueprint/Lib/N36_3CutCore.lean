import IGBlueprint.Lib.N36_3CutCurve
import IGBlueprint.Lib.N36_3CutMatch
import IGBlueprint.Lib.N36_3CutValid
import IGBlueprint.Lib.N36_3CutZero
import IGBlueprint.Lib.N36_3CutOtherStop
import IGBlueprint.Lib.N36_3CutOther
import IGBlueprint.Lib.N36_3CutPhi
import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N35_3FinChdFol
import IGBlueprint.Lib.N35_3FinRebTop
import IGBlueprint.Lib.N35_3FinStpWord

/-!
# Node 36.3: another probe after the cut

A probe `v ≠ u0` which is still in the domain at the cut follows probe `u0` up to the cut. After
it, its branch is the image, under the same chart, of the bare branch of the image of `v`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb

/-- The cut curve read with target `v` is an initial segment of the path of `v`. -/
theorem radialCut_seg {v : ℂ} (hv : v ∈ H) {r : Radial} (hr : Continuous r.tip) (τ : ℝ≥0) :
    radialCut35 r v τ = seg (path v r) 0 τ := by
  have hc : ContinuousOn (fun s : ℝ => pt (r.tip ((τ:ℝ)*s).toNNReal)) unitInterval :=
    (OnePoint.continuous_coe.comp (hr.comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  unfold radialCut35
  rw [N5_2.map_ofFun hc (N59_2.diskToHalf_continuous hv)]
  unfold seg path
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, sub_zero]

/-- A point of the disk domain at time `t` is, in the chart of `u0`, in the component of `u0` of
the complement of the branch of `u0` up to `t`. -/
theorem mem_component_of_dom {u0 v : ℂ} (hu0 : u0 ∈ H) (hv : v ∈ H) {r : Radial}
    (hl : r.life = ⊤) (hr : r.valid) {t : ℝ≥0} (ha : hd u0 v ∈ radialDomain r.W t) :
    pt v ∈ connectedComponentIn
      (half \ (fun s => diskToHalf u0 (pt (r.tip s))) '' Icc 0 t) (pt u0) := by
  have hg : diskGenerated r.W t := hr.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  set f := fun y : ℂ => diskToHalf u0 (pt y) with hf
  have hsub : radialDomain r.W t ⊆ D \ radialTip r.W '' Icc 0 t := by
    rw [hg.2.2.2.2.2]
    exact connectedComponentIn_subset _ _
  have hfc : ContinuousOn f (radialDomain r.W t) := by
    have h1 : ContinuousOn (fun y : ℂ => pt (dh u0 y)) (radialDomain r.W t) := by
      refine OnePoint.continuous_coe.comp_continuousOn ?_
      unfold dh
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
      refine sub_ne_zero.2 fun e => ?_
      have := N33_1Fin.mem_D.1 (hsub hy).1
      rw [← e, norm_one] at this
      exact lt_irrefl _ this
    refine h1.congr fun y hy => diskToHalf_pt fun e => ?_
    have := N33_1Fin.mem_D.1 (hsub hy).1
    rw [e, norm_one] at this
    exact lt_irrefl _ this
  have hpre : IsPreconnected (f '' radialDomain r.W t) := by
    refine IsPreconnected.image ?_ f hfc
    rw [hg.2.2.2.2.2]
    exact isPreconnected_connectedComponentIn
  have hsubF : f '' radialDomain r.W t ⊆
      half \ (fun s => diskToHalf u0 (pt (r.tip s))) '' Icc 0 t := by
    rintro _ ⟨y, hy, rfl⟩
    have hyD := (hsub hy).1
    refine ⟨?_, ?_⟩
    · have h1 : y ≠ 1 := fun e => by
        have := N33_1Fin.mem_D.1 hyD
        rw [e, norm_one] at this
        exact lt_irrefl _ this
      change (if y = 1 then pole else pt ((u0 - y * star u0) / (1 - y))) ∈ half
      rw [if_neg h1]
      have h2 := dh_mem hu0 hyD
      exact ⟨_, h2, rfl⟩
    · rintro ⟨s, hs, he⟩
      have e1 : r.tip s = y := by
        have h1 := backDisk_diskToHalf (u := u0) hu0 (IGBlueprint.Lib.N36_3.norm_tip_le hl hr s)
        have h2 := backDisk_diskToHalf (u := u0) hu0 (N33_1Fin.mem_D.1 hyD).le
        have h3 : diskToHalf u0 (pt (r.tip s)) = diskToHalf u0 (pt y) := he
        rw [h3, h2] at h1
        exact h1.symm
      exact (hsub hy).2 ⟨s, hs, e1⟩
  have h0 : f 0 = pt u0 := by
    show diskToHalf u0 (pt 0) = pt u0
    rw [diskToHalf_pt zero_ne_one]
    simp [dh]
  have haD := (hsub ha).1
  have hav : f (hd u0 v) = pt v := by
    have h1 : hd u0 v ≠ 1 := fun e => by
      have := N33_1Fin.mem_D.1 haD
      rw [e, norm_one] at this
      exact lt_irrefl _ this
    show diskToHalf u0 (pt (hd u0 v)) = pt v
    rw [diskToHalf_pt h1, dh_hd hu0 (sub_star_ne' hu0 (subset_closure hv))]
  have hsc := hpre.subset_connectedComponentIn (x := pt u0)
    ⟨0, zero_mem_radialDomain hg, h0⟩ hsubF
  exact hsc ⟨_, ha, hav⟩

/-- The branch of another probe `v` after the cut. -/
theorem follow_other {K : ℝ} (hK4 : 4 < K) {h T : HField} {u0 v : ℂ} (hu0 : u0 ∈ H) (hv : v ∈ H)
    (hne : v ≠ u0) {b : ℝ} (hb0 : 0 < b) (hbπ : b < π) {r0 r2 : Radial}
    (hr0 : r0 = radialTarget K (cleWord K) u0 h) (hr2 : r2 = radialTarget K (cleWord K) v h)
    (h0 : Good r0 ((cleWord K).circular K u0)) (h2 : Good r2 ((cleWord K).circular K v))
    {c : ℝ≥0} (hgap : gapAt r0 2 c = b) (hfirst : ∀ p < c, gapAt r0 2 p ≠ b)
    (hT : diskTargetField K (cis (b / 2)) T = rotField b (-(b * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-(r0.W c)) (Word.bare.diskConstant K (cis (b / 2))
          - (cleWord K).diskConstant K u0 + r0.W c * (K - 4) / (2 * Real.sqrt K))
        (r0.rechart (((cleWord K).circular K u0).strength K) (chi K) 0 c
          (diskTargetField K u0 h))))
    (ha : hd u0 v ∈ radialDomain r0.W c)
    (hPA : PairAgree K (cleWord K) 2 h u0 v)
    (hreb : ∀ p σ : ℝ≥0, (v-u0)/(v-star u0) ∈ r0.dom p →
      radialCut35 r2 v σ = radialCut35 r0 u0 p →
      ∃ θ : ℝ, ∃ c' ∈ D,
        r2.atCut ((cleWord K).circular K v) σ
            = pull35 θ c' (r0.atCut ((cleWord K).circular K u0) p) ∧
        mob35 θ c' 0 = r0.g p ((v-u0)/(v-star u0)) ∧
        r2.rechart (((cleWord K).circular K v).strength K) (chi K) 0 σ (diskTargetField K v h) =
          coordField dWin (mob35 θ c') (marg35 θ c') (chi K)
            (r0.rechart (((cleWord K).circular K u0).strength K) (chi K) 0 p
              (diskTargetField K u0 h)) ∧
        ∀ d ∈ closure D, diskToHalf v (pt (r2.inv σ d))
          = diskToHalf u0 (pt (r0.inv p (mob35 θ c' d))))
    (hstop : ∀ n : ℕ,
      let σ := stopO (tgt v u0) 2 b n r2
      r2.resume σ ∧ (r2.rest σ).valid ∧ (gapAt r2 2 σ ∈ Ioo 0 (2 * π) →
        let β := gapAt r2 2 σ
        let W2 := r2.W σ
        let C := Word.bare.diskConstant K (cis (β / 2))
        let rb := jointDisk K 0 ((C, Word.bare.circular K (cis (β / 2))),
          rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-W2) (C - (cleWord K).diskConstant K v + W2 * (K - 4) / (2 * Real.sqrt K))
              (r2.rechart (((cleWord K).circular K v).strength K) (chi K) 0 σ
                (diskTargetField K v h))))
        rb.life = ⊤ ∧ (∀ t, rb.W t = r2.W (σ + t) - W2 + β) ∧
          ∀ t, rb.V 1 t = r2.V 2 (σ + t) - W2 + β))
    {y : ℂ} (hy : y ∈ H)
    (hyv : y = dh (cis (b / 2)) (cis (b - r0.W c) * radialMap r0.W c (hd u0 v))) :
    let rb := radialTarget K .bare y T
    ∃ σ : ℝ≥0, (rb.life = ⊤ ∧ rb.valid) ∧
      (∀ t, diskToHalf v (pt (r2.tip (σ + t))) = diskToHalf u0 (pt (radialInv r0.W c
        (cis (r0.W c - b) * backDisk (cis (b / 2)) (diskToHalf y (pt (rb.tip t))))))) ∧
      (∀ t, gapAt r2 2 (σ + t) = gapAt rb 1 t) ∧
      radialCut35 r2 v σ = radialCut35 r0 u0 c := by
  intro rb
  have hK0 : 0 < K := by linarith
  set u' := cis (b / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hb0 (by linarith [Real.pi_pos])
  have hg0 : diskGenerated r0.W c := h0.full.gen c
  have htipc : ∀ {r : Radial}, Full r → Continuous r.tip := by
    intro r hr
    have h1 := hr.2.1.1
    have e : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h1
    exact continuousOn_univ.1 h1
  -- the branch of `v` follows that of `u0` up to the cut
  have hcomp := mem_component_of_dom hu0 hv h0.full.1 h0.full.2.1 ha
  have hsame : ∃ s ∈ unitInterval, (r2.path.map (diskToHalf v)).part 0 s
      = radialCut35 r0 u0 c := by
    have hcomp' : pt v ∈ connectedComponentIn
        (half \ pos K (cleWord K) h u0 '' Icc 0 c) (pt u0) := by
      rw [hr0] at hcomp
      exact hcomp
    obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := hPA c hcomp'
    have hpc : Continuous (pos K (cleWord K) h v) := by
      have h1 : pos K (cleWord K) h v = fun s => diskToHalf v (pt (r2.tip s)) := by
        rw [hr2]
        rfl
      rw [h1]
      exact (N59_2.diskToHalf_continuous hv).comp
        (OnePoint.continuous_coe.comp (htipc h2.full))
    have h1 := ofFun_timeChange (f := pos K (cleWord K) h u0) (g := pos K (cleWord K) h v)
      hpc hσc hσm (fun s hs => (hσ s hs).1) (a := 0) (b := c) zero_le le_rfl
    simp only [hσ0, tsub_zero, zero_add] at h1
    have hcut : radialCut35 r2 v (σ c) = radialCut35 r0 u0 c := by
      rw [radialCut_seg hv (htipc h2.full), radialCut_seg hu0 (htipc h0.full)]
      unfold seg path
      have e : ∀ (τ : ℝ≥0) (x : unitInterval),
          ((0 : ℝ) + ((τ : ℝ) - 0) * (x : ℝ)).toNNReal = τ * (x : ℝ).toNNReal := by
        intro τ x
        rw [zero_add, sub_zero, Real.toNNReal_mul τ.coe_nonneg, Real.toNNReal_coe]
      refine (ofFun_eqOn fun x => ?_).trans (h1.trans (ofFun_eqOn fun x => ?_))
      · rw [e, hr2]
        rfl
      · rw [e, hr0]
        rfl
    obtain ⟨s, hs, he⟩ := cut_part35 h2.full hv (σ c)
    exact ⟨s, hs, he.trans hcut⟩
  obtain ⟨σ, hcut, hdom, hotherb, hfirst'⟩ :=
    other_cut (K := K) (w := cleWord K) hu0 hv hne h0 h2 2 (show 2 < 4 by norm_num)
      (b := b) (τ := c) ha hgap hfirst hsame
  obtain ⟨n, hn⟩ := exists_nat_gt σ
  have hσ : stopO (tgt v u0) 2 b n r2 = σ := stopO_eq hdom hotherb hfirst' hn
  -- the change of target at the common cut
  obtain ⟨θ, c', hc', hat, hmob, hfield, hinv⟩ := hreb c σ ha hcut
  have hW2 : r2.W σ = lift35 θ c' (r0.W c) := congrArg CircleWord.w hat
  have hV2 : r2.V 2 σ = lift35 θ c' (r0.V 2 c) := by
    have h1 := congrArg (fun a : CircleWord => (a.data[2]?).map Prod.fst) hat
    have l0 : 2 < ((cleWord K).circular K u0).data.length := show 2 < 4 by norm_num
    have l2 : 2 < ((cleWord K).circular K v).data.length := show 2 < 4 by norm_num
    simp only [Radial.atCut, pull35, List.getElem?_map, List.getElem?_ofFn] at h1
    rw [dif_pos l0, dif_pos l2] at h1
    simpa using h1
  have hV0 : r0.V 2 c = r0.W c + 2 * π - b := by
    have h1 := hgap
    unfold gapAt fullTurn at h1
    linarith
  have htgt : tgt u' y = cis (b - r0.W c) * mob35 θ c' 0 := by
    have hz : radialMap r0.W c (hd u0 v) ∈ D := by
      have h1 := hg0.2.2.1.surjOn ha
      obtain ⟨w, hw, e⟩ := h1
      rw [← e, hg0.2.2.2.1.1 hw]
      exact hw
    have h2' : cis (b - r0.W c) * radialMap r0.W c (hd u0 v) ∈ D := by
      rw [N33_1Fin.mem_D, norm_mul, norm_cis, one_mul]
      exact N33_1Fin.mem_D.1 hz
    rw [hyv, tgt_dh hu' h2', hmob]
    rfl
  have hcf := change_field (b := b) (W := r0.W c) (θ := θ) (C := Word.bare.diskConstant K u')
    (C0 := (cleWord K).diskConstant K u0) hK0 hc' hu' hy T _ hT htgt
  obtain ⟨hTy, hβ, hmobc⟩ := hcf
  set β := lift35 (ang0 u' y) (cen0 u' y) b with hβdef
  have hβgap : gapAt r2 2 σ = β := by
    rw [← hβ]
    unfold gapAt fullTurn
    rw [hW2, hV2, hV0]
  have hwb : (Word.bare.circular K u').w = b := bare_start K hb0 (by linarith [Real.pi_pos])
  obtain ⟨hβI, hbare⟩ := bare_pull hu' hy K hwb
  rw [← hβdef] at hβI hbare
  obtain ⟨hres, hrest, hgo⟩ := hσ ▸ hstop n
  obtain ⟨hrbl, hrbW, hrbV⟩ := hgo (hβgap ▸ hβI)
  -- the restarted path is the bare branch of the image of `v`
  have hcb : β / 2 ∈ Ioo 0 π := ⟨by linarith [hβI.1], by linarith [hβI.2]⟩
  have hu2 : cis (β / 2) ∈ H := by
    refine cis_half_mem hβI.1 ?_
    exact hβI.2
  have hCb : Word.bare.diskConstant K y = Word.bare.diskConstant K (cis (β / 2)) :=
    diskConst35 K .bare hK4 (bare_branching K hK4).1 _ hu2 y hy
  have hCb' : Word.bare.diskConstant K u' = Word.bare.diskConstant K (cis (β / 2)) :=
    diskConst35 K .bare hK4 (bare_branching K hK4).1 _ hu2 u' hu'
  have hC0 : (cleWord K).diskConstant K u0 = (cleWord K).diskConstant K v :=
    diskConst35 K (cleWord K) hK4 (cle_branching K hK4).1 v hv u0 hu0
  have hW2' : lift35 θ c' (r0.W c) = r2.W σ := hW2.symm
  have hrbeq : rb = jointDisk K 0 ((Word.bare.diskConstant K (cis (β / 2)),
      Word.bare.circular K (cis (β / 2))),
      rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(r2.W σ)) (Word.bare.diskConstant K (cis (β / 2))
            - (cleWord K).diskConstant K v + r2.W σ * (K - 4) / (2 * Real.sqrt K))
          (r2.rechart (((cleWord K).circular K v).strength K) (chi K) 0 σ
            (diskTargetField K v h)))) := by
    show radialTarget K .bare y T = _
    unfold radialTarget
    rw [hTy, hbare, hCb, hfield, hW2', hCb', hC0]
  rw [hβgap] at hrbl hrbW hrbV
  rw [← hrbeq] at hrbl hrbW hrbV
  have hrbv : rb.valid := by
    refine valid_add_const (r := r2.rest σ) (rb := rb) ?_ ?_ hrest (β - r2.W σ) fun t => ?_
    · exact h2.cW.comp (continuous_const.add continuous_id)
    · show r2.life - (σ : ℝ≥0∞) = ⊤
      rw [h2.full.1]
      exact ENNReal.top_sub_coe
    · rw [hrbW t]
      show r2.W (σ + t) - r2.W σ + β = r2.W (σ + t) + (β - r2.W σ)
      ring
  refine ⟨σ, ⟨hrbl, hrbv⟩, fun t => ?_, fun t => ?_, hcut⟩
  · have hf := (chart_follow (u0 := v) (u' := y) (r := r2) (rb := rb) (τ := σ) (b := β) hv hy
      hres h2.cW (h2.full.gen σ) h2.full.1 hrbl hrbv hrbW).2.2.2.2 t
    have he : ‖rb.tip t‖ ≤ 1 := IGBlueprint.Lib.N36_3.norm_tip_le hrbl hrbv t
    set e := rb.tip t with hedef
    rw [hf]
    unfold chartAt
    rw [backDisk_diskToHalf hy he]
    have hd1 : cis (r2.W σ - β) * e ∈ closure D := by
      rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball 0 one_ne_zero,
        mem_closedBall_zero_iff, norm_mul, norm_cis, one_mul]
      exact he
    have h3 := hinv _ hd1
    have h4 := hmobc e
    rw [hW2'] at h4
    change diskToHalf v (pt (r2.inv σ (cis (r2.W σ - β) * e))) = _
    rw [h3, ← h4]
    change diskToHalf u0 (pt (radialInv r0.W c _)) = _
    rw [base_map hu' hy he, backDisk_diskToHalf hu' (mob_le (cen0_mem hu' hy) he)]
  · unfold gapAt
    rw [hrbW t, hrbV t]
    ring

end IGBlueprint.Lib.N36_3
