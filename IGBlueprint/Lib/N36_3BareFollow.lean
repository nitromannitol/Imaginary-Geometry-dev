import IGBlueprint.Lib.N36_3CutAll

/-!
# Node 36.3: another probe after a restart of the bare tree

A probe which agrees with probe `u0` up to the time of the restart has there a clock, and after it
its branch is the image, under the chart of the restart, of the bare branch of its image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb

/-- The clock of a probe `v` which agrees with `u0` up to the time `c`. -/
theorem pair_clock {K : ℝ} {w : Word} {i : ℕ} {h : HField} {u0 v : ℂ} (hu0 : u0 ∈ H) (hv : v ∈ H)
    {r0 r2 : Radial} (hr0 : r0 = radialTarget K w u0 h) (hr2 : r2 = radialTarget K w v h)
    (h0 : Full r0) (h2 : Full r2) {c : ℝ≥0} (ha : hd u0 v ∈ radialDomain r0.W c)
    (hPA : PairAgree K w i h u0 v) :
    ∃ ρ : ℝ≥0 → ℝ≥0, ContinuousOn ρ (Icc 0 c) ∧ MonotoneOn ρ (Icc 0 c) ∧ ρ 0 = 0 ∧
      (∀ s ≤ c, pos K w h u0 s = pos K w h v (ρ s) ∧
        (gapAt (radialTarget K w u0 h) i s = 0 ↔ gapAt (radialTarget K w v h) i (ρ s) = 0) ∧
        (gapAt (radialTarget K w u0 h) i s = fullTurn ↔
          gapAt (radialTarget K w v h) i (ρ s) = fullTurn) ∧
        (gapAt (radialTarget K w u0 h) i s ∈ Ioo 0 fullTurn ↔
          gapAt (radialTarget K w v h) i (ρ s) ∈ Ioo 0 fullTurn)) ∧
      radialCut35 r2 v (ρ c) = radialCut35 r0 u0 c := by
  have htipc : ∀ {r : Radial}, Full r → Continuous r.tip := by
    intro r hr
    have h1 := hr.2.1.1
    have e : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h1
    exact continuousOn_univ.1 h1
  have hcomp := mem_component_of_dom hu0 hv h0.1 h0.2.1 ha
  have hcomp' : pt v ∈ connectedComponentIn (half \ pos K w h u0 '' Icc 0 c) (pt u0) := by
    rw [hr0] at hcomp
    exact hcomp
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := hPA c hcomp'
  refine ⟨σ, hσc, hσm, hσ0, hσ, ?_⟩
  have hpc : Continuous (pos K w h v) := by
    have h1 : pos K w h v = fun s => diskToHalf v (pt (r2.tip s)) := by
      rw [hr2]
      rfl
    rw [h1]
    exact (N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp (htipc h2))
  have h1 := ofFun_timeChange (f := pos K w h u0) (g := pos K w h v)
    hpc hσc hσm (fun s hs => (hσ s hs).1) (a := 0) (b := c) zero_le le_rfl
  simp only [hσ0, tsub_zero, zero_add] at h1
  rw [radialCut_seg hv (htipc h2), radialCut_seg hu0 (htipc h0)]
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

/-- Two times at which a branch has the same initial piece are equal. -/
theorem time_of_cut {v : ℂ} (hv : v ∈ H) {r : Radial} (hr : Full r) {a b : ℝ≥0}
    (h : radialCut35 r v a = radialCut35 r v b) : a = b := by
  have htip : Continuous r.tip := by
    have h1 := hr.2.1.1
    have e : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hr.1]
    rw [e] at h1
    exact continuousOn_univ.1 h1
  have hF := path_trace hv hr.1 hr.2.1
  rw [radialCut_seg hv htip, radialCut_seg hv htip] at h
  have h1 := congrArg Curve.trace h
  rw [seg_trace hF.cont a.coe_nonneg, seg_trace hF.cont b.coe_nonneg] at h1
  have h2 := hF.cap a b a.coe_nonneg b.coe_nonneg h1.ge
  have h3 := hF.cap b a b.coe_nonneg a.coe_nonneg h1.le
  exact NNReal.coe_injective (le_antisymm h3 h2)

/-- The branch of another probe `v` after a restart of the bare tree. -/
theorem follow_bare {K : ℝ} (hK4 : 4 < K) {h T : HField} {u0 v : ℂ} (hu0 : u0 ∈ H) (hv : v ∈ H)
    {β : ℝ} (hβ : β ∈ Ioo 0 (2 * π)) {r0 r2 : Radial}
    (h0 : Good r0 (Word.bare.circular K u0)) (h2 : Good r2 (Word.bare.circular K v))
    (hr2 : r2 = radialTarget K .bare v h)
    {c : ℝ≥0} (hgap : gapAt r0 1 c = β)
    (hT : diskTargetField K (cis (β / 2)) T = rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-(r0.W c)) (Word.bare.diskConstant K (cis (β / 2))
          - Word.bare.diskConstant K u0 + r0.W c * (K - 4) / (2 * Real.sqrt K))
        (r0.rechart ((Word.bare.circular K u0).strength K) (chi K) 0 c
          (diskTargetField K u0 h))))
    (ha : hd u0 v ∈ radialDomain r0.W c)
    (hreb : ∀ p σ : ℝ≥0, (v-u0)/(v-star u0) ∈ r0.dom p →
      radialCut35 r2 v σ = radialCut35 r0 u0 p →
      ∃ θ : ℝ, ∃ c' ∈ D,
        r2.atCut (Word.bare.circular K v) σ
            = pull35 θ c' (r0.atCut (Word.bare.circular K u0) p) ∧
        mob35 θ c' 0 = r0.g p ((v-u0)/(v-star u0)) ∧
        r2.rechart ((Word.bare.circular K v).strength K) (chi K) 0 σ (diskTargetField K v h) =
          coordField dWin (mob35 θ c') (marg35 θ c') (chi K)
            (r0.rechart ((Word.bare.circular K u0).strength K) (chi K) 0 p
              (diskTargetField K u0 h)) ∧
        ∀ d ∈ closure D, diskToHalf v (pt (r2.inv σ d))
          = diskToHalf u0 (pt (r0.inv p (mob35 θ c' d))))
    {σs : ℕ → ℝ≥0} (hex : ∃ n, radialCut35 r2 v (σs n) = radialCut35 r0 u0 c)
    (hstop : ∀ n : ℕ,
      let σ := σs n
      r2.resume σ ∧ (r2.rest σ).valid ∧ (gapAt r2 1 σ ∈ Ioo 0 (2 * π) →
        let β := gapAt r2 1 σ
        let W2 := r2.W σ
        let C := Word.bare.diskConstant K (cis (β / 2))
        let rb := jointDisk K 0 ((C, Word.bare.circular K (cis (β / 2))),
          rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-W2) (C - Word.bare.diskConstant K v + W2 * (K - 4) / (2 * Real.sqrt K))
              (r2.rechart ((Word.bare.circular K v).strength K) (chi K) 0 σ
                (diskTargetField K v h))))
        rb.life = ⊤ ∧ (∀ t, rb.W t = r2.W (σ + t) - W2 + β) ∧
          ∀ t, rb.V 1 t = r2.V 1 (σ + t) - W2 + β))
    {y : ℂ} (hy : y ∈ H)
    (hyv : y = dh (cis (β / 2)) (cis (β - r0.W c) * radialMap r0.W c (hd u0 v))) :
    let rb := radialTarget K .bare y T
    ∃ n, (rb.life = ⊤ ∧ rb.valid) ∧
      (∀ t, diskToHalf v (pt (r2.tip (σs n + t))) = diskToHalf u0 (pt (radialInv r0.W c
        (cis (r0.W c - β) * backDisk (cis (β / 2)) (diskToHalf y (pt (rb.tip t))))))) ∧
      (∀ t, gapAt r2 1 (σs n + t) = gapAt rb 1 t) ∧
      radialCut35 r2 v (σs n) = radialCut35 r0 u0 c := by
  intro rb
  have hK0 : 0 < K := by linarith
  set u' := cis (β / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hβ.1 hβ.2
  have hg0 : diskGenerated r0.W c := h0.full.gen c
  obtain ⟨n, hcut⟩ := hex
  refine ⟨n, ?_⟩
  set σ := σs n with hσ
  -- the change of target at the common cut
  obtain ⟨θ, c', hc', hat, hmob, hfield, hinv⟩ := hreb c σ ha hcut
  have hW2 : r2.W σ = lift35 θ c' (r0.W c) := congrArg CircleWord.w hat
  have hV2 : r2.V 1 σ = lift35 θ c' (r0.V 1 c) := by
    have h1 := congrArg (fun a : CircleWord => (a.data[1]?).map Prod.fst) hat
    have l0 : 1 < (Word.bare.circular K u0).data.length := show 1 < 3 by norm_num
    have l2 : 1 < (Word.bare.circular K v).data.length := show 1 < 3 by norm_num
    simp only [Radial.atCut, pull35, List.getElem?_map, List.getElem?_ofFn] at h1
    rw [dif_pos l0, dif_pos l2] at h1
    simpa using h1
  have hV0 : r0.V 1 c = r0.W c + 2 * π - β := by
    have h1 := hgap
    unfold gapAt fullTurn at h1
    linarith
  have htgt : tgt u' y = cis (β - r0.W c) * mob35 θ c' 0 := by
    have hz : radialMap r0.W c (hd u0 v) ∈ D := by
      have h1 := hg0.2.2.1.surjOn ha
      obtain ⟨w, hw, e⟩ := h1
      rw [← e, hg0.2.2.2.1.1 hw]
      exact hw
    have h2' : cis (β - r0.W c) * radialMap r0.W c (hd u0 v) ∈ D := by
      rw [N33_1Fin.mem_D, norm_mul, norm_cis, one_mul]
      exact N33_1Fin.mem_D.1 hz
    rw [hyv, tgt_dh hu' h2', hmob]
    rfl
  have hcf := change_field (b := β) (W := r0.W c) (θ := θ) (C := Word.bare.diskConstant K u')
    (C0 := Word.bare.diskConstant K u0) hK0 hc' hu' hy T _ hT htgt
  obtain ⟨hTy, hβ', hmobc⟩ := hcf
  set β2 := lift35 (ang0 u' y) (cen0 u' y) β with hβ2def
  have hβgap : gapAt r2 1 σ = β2 := by
    rw [← hβ']
    unfold gapAt fullTurn
    rw [hW2, hV2, hV0]
  have hwb : (Word.bare.circular K u').w = β := bare_start K hβ.1 hβ.2
  obtain ⟨hβI, hbare⟩ := bare_pull hu' hy K hwb
  rw [← hβ2def] at hβI hbare
  obtain ⟨hres, hrest, hgo⟩ := hstop n
  rw [← hσ] at hres hrest hgo
  obtain ⟨hrbl, hrbW, hrbV⟩ := hgo (hβgap ▸ hβI)
  -- the restarted path is the bare branch of the image of `v`
  have hu2 : cis (β2 / 2) ∈ H := cis_half_mem hβI.1 hβI.2
  have hCb : Word.bare.diskConstant K y = Word.bare.diskConstant K (cis (β2 / 2)) :=
    diskConst35 K .bare hK4 (bare_branching K hK4).1 _ hu2 y hy
  have hCb' : Word.bare.diskConstant K u' = Word.bare.diskConstant K (cis (β2 / 2)) :=
    diskConst35 K .bare hK4 (bare_branching K hK4).1 _ hu2 u' hu'
  have hC0 : Word.bare.diskConstant K u0 = Word.bare.diskConstant K v :=
    diskConst35 K .bare hK4 (bare_branching K hK4).1 v hv u0 hu0
  have hW2' : lift35 θ c' (r0.W c) = r2.W σ := hW2.symm
  have hrbeq : rb = jointDisk K 0 ((Word.bare.diskConstant K (cis (β2 / 2)),
      Word.bare.circular K (cis (β2 / 2))),
      rotField β2 (-(β2 * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(r2.W σ)) (Word.bare.diskConstant K (cis (β2 / 2))
            - Word.bare.diskConstant K v + r2.W σ * (K - 4) / (2 * Real.sqrt K))
          (r2.rechart ((Word.bare.circular K v).strength K) (chi K) 0 σ
            (diskTargetField K v h)))) := by
    show radialTarget K .bare y T = _
    unfold radialTarget
    rw [hTy, hbare, hCb, hfield, hW2', hCb', hC0]
  rw [hβgap] at hrbl hrbW hrbV
  rw [← hrbeq] at hrbl hrbW hrbV
  have hrbv : rb.valid := by
    refine valid_add_const (r := r2.rest σ) (rb := rb) ?_ ?_ hrest (β2 - r2.W σ) fun t => ?_
    · exact h2.cW.comp (continuous_const.add continuous_id)
    · show r2.life - (σ : ℝ≥0∞) = ⊤
      rw [h2.full.1]
      exact ENNReal.top_sub_coe
    · rw [hrbW t]
      show r2.W (σ + t) - r2.W σ + β2 = r2.W (σ + t) + (β2 - r2.W σ)
      ring
  refine ⟨⟨hrbl, hrbv⟩, fun t => ?_, fun t => ?_, hcut⟩
  · have hf := (chart_follow (u0 := v) (u' := y) (r := r2) (rb := rb) (τ := σ) (b := β2) hv hy
      hres h2.cW (h2.full.gen σ) h2.full.1 hrbl hrbv hrbW).2.2.2.2 t
    have he : ‖rb.tip t‖ ≤ 1 := IGBlueprint.Lib.N36_3.norm_tip_le hrbl hrbv t
    set e := rb.tip t with hedef
    rw [hf]
    unfold chartAt
    rw [backDisk_diskToHalf hy he]
    have hd1 : cis (r2.W σ - β2) * e ∈ closure D := by
      rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball 0 one_ne_zero,
        mem_closedBall_zero_iff, norm_mul, norm_cis, one_mul]
      exact he
    have h3 := hinv _ hd1
    have h4 := hmobc e
    rw [hW2'] at h4
    change diskToHalf v (pt (r2.inv σ (cis (r2.W σ - β2) * e))) = _
    rw [h3, ← h4]
    change diskToHalf u0 (pt (radialInv r0.W c _)) = _
    rw [base_map hu' hy he, backDisk_diskToHalf hu' (mob_le (cen0_mem hu' hy) he)]
  · unfold gapAt
    rw [hrbW t, hrbV t]
    ring

end IGBlueprint.Lib.N36_3
