import IGBlueprint.Lib.N27_5ReadLaw
import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_5_SeedDetect
import IGBlueprint.Lib.N27_5_SeedBlocks
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N22_1RayMeas
import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1Fresh

/-! 27.5, capture: a fixed list of points detects every visible passage of
one view.

`ray_path` says that, up to the time of a live parameter, the position of
the passage of one ray sample is read from a single continuous record of
the ray. `fixList` then chooses the points by `seed_detect`, applied to
the countably many rational time intervals of the countably many records.

The flowing hypothesis on `k` is used for the logarithmic tip of the ray;
both callers of `fixList` have it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric

local instance : BorelSpace Sph := ⟨rfl⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem ray_path {P : Measure Ω} {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    (hp : p.good) (hq : p.q < 4) (hfv : b.valid) (hconn : IsConnected (points b.U))
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, (∀ n, Continuous (γ x n).η) ∧
      ∀ t, Ray.live (around b.U z) (γ x) t → ∃ n, ∀ s ≤ t,
        Complex.exp (Ray.logPath (around b.U z) (γ x) s) + z = (γ x n).η s + z := by
  by_cases htop : b.U = ⊤
  · have hsam := hs.2.2
    simp only [htop, ↓reduceIte] at hsam
    obtain ⟨e, heLaw, hseq⟩ := hsam
    have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
      (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)
    have hent : ∀ᵐ y ∂entrance p, N29_1.LogProps y.1 ∧ Continuous y.1.tipLog :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ Continuous (e x).tipLog :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    have har : around b.U z = ⊤ := by simp [around, htop]
    filter_upwards [he, hseq] with x hx hsq
    obtain ⟨i, -, hγx⟩ := hsq
    rw [har, hγx]
    have htp := hx.1.toTipProps
    have hη : ∀ n s, (((e x).addIndex i).sequence n).η s =
        (e x).η (min ((e x).exitTime (exhauster ⊤ n)) s) := by
      intro n s
      have hT : ((e x).addIndex i).exitTime (exhauster ⊤ n) =
          (e x).exitTime (exhauster ⊤ n) := rfl
      show (e x).η (min (((e x).addIndex i).exitTime (exhauster ⊤ n)) s) = _
      rw [hT]
    refine ⟨fun n => ?_, fun t _ => ?_⟩
    · have : (((e x).addIndex i).sequence n).η =
          fun s => (e x).η (min ((e x).exitTime (exhauster ⊤ n)) s) := funext (hη n)
      rw [this]
      exact htp.cont.comp (continuous_const.min continuous_id)
    · obtain ⟨n, hn⟩ := N29_1.live_sequence htp i t
      rw [N29_1.endTime_sequence htp] at hn
      refine ⟨n, fun s hst => ?_⟩
      rw [hη, min_eq_right (hst.trans hn), N29_1.logPath_sequence htp, N29_1.exp_deck,
        N29_1.exp_tipLog (hx.1.tip s) (hx.1.ne s)]
  · set V := around b.U z with hVdef
    have hzU : z ∈ points b.U := hs.1
    have hprop := N25_1.properData_around hfv hconn htop hzU (θ * p.σ)
    have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
    have hex := N27_1.exhausts_exhauster h22 hp hprop
    have hMax := N27_1.maximal_spec h22 hp hprop
    have hsam := hs.2.2
    simp only [htop, ↓reduceIte] at hsam
    have hlv : ∀ᵐ y ∂maximal p V (fun w => b.m (w + z) + θ * p.σ),
        Ray.consistent (exhauster V) y.1 ∧ ∀ i,
          Continuous (y.1 i).η ∧
          (y.1 i).admissibleTo ((y.1 i).exitTime (exhauster V i)) ∧
          (y.1 i).ordinaryTo ((y.1 i).exitTime (exhauster V i)) := by
      refine hMax.2.1.and (ae_all_iff.2 fun i => ?_)
      have hl := N27_1.hasLawOn_maximal h22 hp hprop i
      have hP := N27_1.exitJoint_spec h22 hp hprop (hex.1 i).1
      have hO := (N23_1Strict.n23_1_strict p hp hq).2.1 V (exhauster V i) _ hprop (hex.1 i).1
      have h2 : ∀ᵐ y ∂(maximal p V (fun w => b.m (w + z) + θ * p.σ)).map
          (fun x => (x.1 i, x.2)),
          Continuous y.1.η ∧ y.1.admissibleTo (y.1.exitTime (exhauster V i)) ∧
          y.1.ordinaryTo (y.1.exitTime (exhauster V i)) := by
        rw [hl.2]
        filter_upwards [hP.2.1, hO] with y hy hy'
        exact ⟨(N22_1.continuous_stopped_plane hy.1 hy.2.1).1.2, hy.2.1, hy'⟩
      exact ae_of_ae_map hl.1 h2
    have h3 := ae_of_ae_map hsam.1
      (show ∀ᵐ q ∂P.map (fun x => (γ x, moveField V z (θ * p.σ) (h x))),
        Ray.consistent (exhauster V) q.1 ∧ ∀ i,
          Continuous (q.1 i).η ∧
          (q.1 i).admissibleTo ((q.1 i).exitTime (exhauster V i)) ∧
          (q.1 i).ordinaryTo ((q.1 i).exitTime (exhauster V i)) by
        rw [hsam.2]; exact hlv)
    filter_upwards [h3] with x hx
    obtain ⟨hC, hx⟩ := hx
    refine ⟨fun n => (hx n).1, fun t ht => ?_⟩
    obtain ⟨n, hn⟩ := ht
    refine ⟨n, fun s hst => ?_⟩
    have hsn : s ≤ Ray.endTime V (γ x) n := hst.trans hn
    have hlive : Ray.live V (γ x) s := ⟨n, hsn⟩
    have hgeo : (Ray.atClock V (γ x) s).geometricTo s :=
      N25_6.atClock_geometric (fun m => (hx m).2.1) hlive
    have hat : (Ray.atClock V (γ x) s).atTip s := (hgeo.2.2.2 s le_rfl).2.1
    set m := sInf {m | s ≤ Ray.endTime V (γ x) m} with hm
    have hsm : s ≤ Ray.endTime V (γ x) m :=
      Nat.sInf_mem (s := {m | s ≤ Ray.endTime V (γ x) m}) hlive
    have hmn : m ≤ n := Nat.sInf_le hsn
    have hηm : (Ray.atClock V (γ x) s).η s = (γ x m).η s := by
      show (γ x m).η (min s s) = _
      rw [min_self]
    have hne : (Ray.atClock V (γ x) s).η s ≠ 0 := by
      rw [hηm]
      exact ((hx m).2.2.2.2 s hsm).1
    have hmn' : (γ x m).η s = (γ x n).η s := by
      have h1 := (N25_6.ordered_absolute_record hex hC (fun i => (hx i).2.1) hmn).2 s hsm
      have h2 := congrArg (fun a : PlaneRay => a.η s) h1
      change (γ x m).η (min s s) = (γ x n).η (min s s) at h2
      rwa [min_self] at h2
    show Complex.exp ((Ray.atClock V (γ x) s).tipLog s) + z = (γ x n).η s + z
    rw [N29_1.exp_tipLog hat hne, hηm, hmn']

/-- **Fixed list.** -/
theorem fixList {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) (P : Measure Ω)
    (hp : IsProbabilityMeasure P) (O D U : Window) (hD : Disk D) (hU : Disk U)
    (hDU : insideCompactly D U) (hUO : insideCompactly U O) (d : View Ω)
    (hd : d.valid P k O) (m : ℤ) :
    ∃ w : ℕ → ℂ, denseList U w ∧
      AEMeasurable (fun x => restrictField D (d.read O x)) P ∧
      P.map (fun x => restrictField D (d.read O x)) ≪
        (diskLaw0 U).map (restrictField D) ∧
      ∀ᵐ x ∂P, ∀ s, Visible R (restrictField D (d.read O x)) (d.line x m) s →
        OnList R (restrictField D (d.read O x)) (d.line x m) s w := by
  obtain ⟨hmF, hac⟩ := read_law hU hDU hUO hd
  set F : Ω → Fld D := fun x => restrictField D (d.read O x) with hF
  have hd' := hd
  obtain ⟨hgood, hqk, hfits, -, hs, -, -⟩ := hd'
  have hq : d.p.q < 4 := hqk ▸ hk.2
  set V := around d.b.U d.l.z with hV
  have hpath := ray_path hgood hq hfits.1 hfits.2.1 hs
  set off : ℝ := -d.θ * d.p.σ - (m : ℝ) * d.p.r with hoff
  have hoffset : ∀ x, (d.line x m).offset = off := fun _ => rfl
  -- the field read by the test
  set H : Ω → Fld D := fun x => shift (F x) (-off) with hH
  have hHm : AEMeasurable H P :=
    (N25_2.measurable_add_fld (regular D fun _ => -off)).comp_aemeasurable hmF
  -- the countably many records
  let J := ℚ × ℚ × ℕ
  let pa : J → Ω → ℝ → Sph := fun j x u =>
    pt ((d.γ x j.2.2).η ((j.1 : ℝ) + ((j.2.1 : ℝ) - (j.1 : ℝ)) * u) + d.l.z)
  set g : J → Ω → Curve := fun j x => Curve.ofFun (pa j x) with hg
  have hγ : AEMeasurable d.γ P := hs.2.1
  have hηm : ∀ (n : ℕ) (s : ℝ), AEMeasurable (fun x => (d.γ x n).η s) P := fun n s =>
    (N24_5.measurable_rayη s).comp_aemeasurable
      ((measurable_pi_apply n).comp_aemeasurable hγ)
  have hgm : ∀ j, AEMeasurable (g j) P := by
    intro j
    refine N25_6.aemeasurable_curve_ofFun ?_ fun u => ?_
    · filter_upwards [hpath] with x hx
      have hlin : Continuous fun u : unitInterval =>
          (j.1 : ℝ) + ((j.2.1 : ℝ) - (j.1 : ℝ)) * (u : ℝ) :=
        continuous_const.add (continuous_const.mul continuous_subtype_val)
      exact (OnePoint.continuous_coe : Continuous pt).comp
        (((hx.1 j.2.2).comp hlin).add continuous_const)
    · exact (OnePoint.continuous_coe : Continuous pt).measurable.comp_aemeasurable
        ((hηm _ _).add_const _)
  -- measurable versions and the detecting points
  let H' : Ω → Fld D := hHm.mk H
  let g' : J → Ω → Curve := fun j => (hgm j).mk (g j)
  have hagree : ∀ᵐ x ∂P, H x = H' x ∧ ∀ j, g j x = g' j x :=
    hHm.ae_eq_mk.and (ae_all_iff.2 fun j => (hgm j).ae_eq_mk)
  obtain ⟨en, hen⟩ := exists_surjective_nat J
  let E : ℕ → Set (Ω × ℂ) := fun i =>
    (fun y : Ω × ℂ => (H' y.1, y.2, g' (en i) y.1)) ⁻¹'
      {y : Fld D × ℂ × Curve | R D y.1 y.2.1 y.2.2}
  have hE : ∀ i, MeasurableSet (E i) := fun i =>
    (hr.1 D hD).preimage ((hHm.measurable_mk.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((hgm (en i)).measurable_mk.comp measurable_fst)))
  haveI := hp
  obtain ⟨C, hCc, hCD, -, hdet⟩ := seed_detect P (W := points D) D.isOpen E hE
  have hDU' : points D ⊆ points U := subset_closure.trans hDU.2
  obtain ⟨c0, ρ0, hρ0, hball⟩ := hU
  have hUne : (points U).Nonempty := by rw [hball]; exact ⟨c0, mem_ball_self hρ0⟩
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (points U)
  set C' : Set ℂ := C ∪ Subtype.val '' Q with hC'
  have hC'U : C' ⊆ points U :=
    union_subset (hCD.trans hDU') (Subtype.coe_image_subset _ _)
  have hC'd : points U ⊆ closure C' := by
    intro w hw
    refine closure_mono (subset_union_right : Subtype.val '' Q ⊆ C') ?_
    exact closure_subtype.1 (hQd ⟨w, hw⟩)
  obtain ⟨w, hw, hwC⟩ := seed_blocks (hCc.union (hQc.image _)) hC'U hC'd hUne
  refine ⟨w, hw, hmF, hac, ?_⟩
  filter_upwards [hpath, hagree, hdet] with x hx hag hdx
  intro s hvis
  obtain ⟨r, t, hrs, hst, hI, hmaps, hinj, hvol⟩ := hvis
  have hrt : (r : ℝ) ≤ t := (hrs.trans hst).le
  have htlive : Ray.live V (d.γ x) t := hI (right_mem_Icc.2 hrt)
  obtain ⟨n, hn⟩ := hx.2 t htlive
  obtain ⟨i, hi⟩ := hen (r, t, n)
  have hpos : ∀ v ≤ (t : ℝ), (d.line x m).pos v = (d.γ x n).η v + d.l.z := by
    intro v hv
    show Complex.exp (deck m (Ray.logPath V (d.γ x) v)) + d.l.z = _
    rw [N29_1.exp_deck]
    exact hn v hv
  have hpiece : (d.line x m).piece r t = g (r, t, n) x := by
    show Curve.ofFun _ = Curve.ofFun _
    have : ∀ u : unitInterval,
        pt ((d.line x m).pos ((r : ℝ) + ((t : ℝ) - r) * (u : ℝ))) = pa (r, t, n) x u := by
      intro u
      have h1 : (r : ℝ) + ((t : ℝ) - r) * (u : ℝ) ≤ t := by
        nlinarith [u.2.2, u.2.1]
      rw [hpos _ h1]
    unfold Curve.ofFun
    congr 2
    funext c
    exact propext (forall_congr' fun u => by dsimp only; rw [this u])
  have hH'x : shift (F x) (-(d.line x m).offset) = H' x := by
    rw [hoffset]
    exact hag.1
  have hpg : (d.line x m).piece r t = g' (en i) x := by
    rw [hpiece, hi]
    exact hag.2 _
  have hvol' : 0 < volume {v ∈ points D | (x, v) ∈ E i} := by
    refine hvol.trans_le (measure_mono fun v hv => ⟨hv.1, ?_⟩)
    have h2 := hv.2
    rw [hH'x, hpg] at h2
    exact h2
  obtain ⟨v, hvC, hvE⟩ := (hdx i).1 hvol'
  obtain ⟨f, -, hf⟩ := hwC v (Or.inl hvC)
  refine ⟨r, t, hrs, hst, hI, hmaps, hinj, f 0, ?_, ?_⟩
  · rw [hf 0]; exact hCD hvC
  · rw [hf 0, hH'x, hpg]
    exact hvE

end IGBlueprint.Lib.N27_5
