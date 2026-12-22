import IGBlueprint.S08Data
import IGBlueprint.Lib.N8_2FarUnique
import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N2_4Swallow
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N6_1Setup
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N8_3FarReady
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 8.3, piece P5: a walk which stops away from the old marks stops beyond the far mark
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_2Up
  IGBlueprint.Lib.StageLaw

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The word with the far mark is legal. -/
theorem lastLeft_ready {u : Word} (hu : u.ready) {L : ℝ} (hL : 0 < L) (hb : Beyond u L) :
    (u.lastLeft L).ready := by
  refine ready_farLeft hu (fun p hp => ?_) (neg_lt_zero.2 hL)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (abs_lt.1 (hb _ (N14_1.mem_marks_left u ⟨i, hi⟩))).1.le

/-- Auxiliary: if `rightImg g x T = W T` and `W T < rightImg g y T` with `0 ≤ x`, `0 < y`,
then `y` is `Alive` at `T` (if `¬ Alive g y T`, then `rightImg g y T = W T` by `tip_at_contact`). -/
theorem alive_of_lt_rightImg_at_contact {W : ℝ≥0 → ℝ} {L : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hg : InteractingSLE.IsGeneratingTrace W L η) (hW : Continuous W) (hW0 : W 0 = 0)
    {x y : ℝ} (hx : 0 ≤ x) {τ : ℝ≥0} (hτ0 : 0 < τ) (hτL : (τ : ℝ≥0∞) ≤ L)
    (hcoll : rightImg (fun s : ℝ => W s.toNNReal) x τ = W τ)
    (hlt : W τ < rightImg (fun s : ℝ => W s.toNNReal) y τ) :
    Alive (fun s : ℝ => W s.toNNReal) y τ := by
  have hD : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  by_contra hna
  have hsub : imgSet (fun s : ℝ => W s.toNNReal) x τ ⊆ imgSet (fun s : ℝ => W s.toNNReal) y τ := by
    rintro g ⟨z, hxz, hz, rfl⟩
    exact ⟨z, lt_of_not_ge fun hzy => hna (hz.of_le hD hzy τ.coe_nonneg), hz, rfl⟩
  have h1 : rightImg (fun s : ℝ => W s.toNNReal) y τ ≤ rightImg (fun s : ℝ => W s.toNNReal) x τ :=
    csInf_le_csInf (imgSet_bddBelow hD y τ.coe_nonneg) (imgSet_nonempty hD x τ.coe_nonneg) hsub
  linarith

/-- **Deterministic terminal endpoint bound**: on any generated frozen stage of `v' = u.lastLeft L`
(`u.ready`, `Beyond u B`, `0 < B < L`, `∀ s, -2 < u.total s`) with finite positive lifetime `T > t`
such that `∀ s ≥ t, B < ‖a.η s‖`, the terminal endpoint must satisfy `x ≤ -L` and
`a.endPoint = realPt x`. -/
theorem endPoint_le_neg_L {k B L : ℝ} (hB : 0 < B) (hBL : B < L) {u : Word} (hu : u.ready)
    (hbu : Beyond u B) (htot : ∀ s, -2 < u.total s) {a : Stage} {b : ℝ≥0 → ℝ}
    (hg : a.generated) (hfrz : a.toDrive.frozen (u.lastLeft L))
    (hp : IsIntegratedSLEPath k (u.lastLeft L).xL (u.lastLeft L).xR (u.lastLeft L).ρL
      (u.lastLeft L).ρR a.W (a.toDrive.left (u.lastLeft L)) (a.toDrive.right (u.lastLeft L)) b a.life)
    (hne0 : a.life ≠ 0) (hfin : a.life < ⊤) (hfarT : B < ‖a.η a.life.toNNReal‖) :
    ∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x := by
  set v := u.lastLeft L with hvdef
  have hL : 0 < L := hB.trans hBL
  have hvo : v.ordered := (lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)).1
  have hvr : v.ready := lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)
  have hW : Continuous a.W := hfrz.1
  have hW0 : a.W 0 = 0 := hp.1
  have hgc : Continuous a.realDriver := continuous_realDriver hW
  set T : ℝ≥0 := a.life.toNNReal with hTdef
  have hTe : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T := ENNReal.toNNReal_pos hne0 hfin.ne
  haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  change B < ‖a.η T‖ at hfarT
  have hfp := hp.isSLEPathUpTo le_rfl
  -- Identify `a.left v i T` and `a.right v j T` with `limg` and `rightImg` by continuity from `< T`
  have hVL_eq : ∀ i : Fin v.left.length, a.toDrive.left v i T = limg a.realDriver (v.xL i) T := fun i =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .left i).continuousOn (continuous_imgL hgc v i).continuousOn
      fun s hs => path_imgL hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) i
  have hVR_eq : ∀ j : Fin v.right.length, a.toDrive.right v j T = rightImg a.realDriver (v.xR j) T := fun j =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .right j).continuousOn (continuous_imgR hgc v j).continuousOn
      fun s hs => path_imgR hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) j
  -- ThresholdCondition holds at `T`
  have htend : Tendsto (fun s => (a.W s, fun i => a.toDrive.left v i s, fun j => a.toDrive.right v j s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left v i T, fun j => a.toDrive.right v j T)) :=
    ((hW.prodMk ((continuous_pi fun i : Fin v.left.length => hfrz.2.1 .left i.val).prodMk
      (continuous_pi fun j : Fin v.right.length => hfrz.2.1 .right j.val))).tendsto T).mono_left
      nhdsWithin_le_nhds
  have hthr := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T hT0 hTe _ _ _ htend
  -- Check the outermost left index `iL` with `v.xL iL = -L`
  set iL : Fin v.left.length := ⟨u.left.length, by simp [v, Word.lastLeft]⟩ with hiLdef
  have hxL_iL : v.xL iL = -L := by
    show ((u.left ++ [(-L, -2 - u.total .left)]).get iL).1 = -L
    show ((u.left ++ [(-L, -2 - u.total .left)])[u.left.length]'(by simp)).1 = -L
    simp
  by_cases hcollL : a.toDrive.left v iL T = a.W T
  · -- Case 1: `-L` collides with `W` at `T`; apply `tip_at_contact` to `N1_1.reflStage a`!
    have hlimg_eq : rightImg (fun s : ℝ => (-a.W s.toNNReal)) L T = -a.W T := by
      have h1 := hVL_eq iL
      rw [hcollL, hxL_iL, limg, neg_neg] at h1
      change a.W T = -rightImg (fun s : ℝ => -a.W s.toNNReal) L T at h1
      linarith
    have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 (Continuous.neg hW)
      (by show -a.W 0 = 0; rw [hW0, neg_zero]) hL.le hT0 hTe.le hlimg_eq
    have him_refl : ((N1_1.reflStage a).η T).im = (a.η T).im := by
      show (-(starRingEnd ℂ) (a.η T)).im = (a.η T).im; simp
    have hre_refl : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
      show (-(starRingEnd ℂ) (a.η T)).re = -(a.η T).re; simp
    have him0 : (a.η T).im = 0 := by linarith [htip.1, him_refl]
    have hre_le : (a.η T).re ≤ -L := by linarith [htip.2.1, hre_refl]
    refine ⟨(a.η T).re, hre_le, ?_⟩
    unfold Stage.endPoint
    rw [if_neg hfin.ne]
    show pt (a.η T) = pt ((a.η T).re : ℂ)
    congr 1
    exact Complex.ext rfl (by simp [him0])
  · -- Case 2: `-L` does NOT collide with `W` at `T` -> derive contradiction to `B < ‖a.η T‖`!
    exfalso
    rcases hthr with hLthr | hRthr
    · -- Left threshold with `iL ∉ S_L`: all marks in `S_L` are marks of `u` inside `(-B, 0]`
      set SL := Finset.univ.filter (fun i : Fin v.left.length => a.toDrive.left v i T = a.W T)
      have hSL_ne : SL.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        change ∑ i ∈ SL, v.ρL i ≤ -2 at hLthr
        rw [hemp, Finset.sum_empty] at hLthr; norm_num at hLthr
      -- `iL ∉ SL`, and not all old left marks of `u` can be in `SL` (else sum = `u.total .left > -2`)
      have hiL_not : iL ∉ SL := by simp [SL, hcollL]
      have hex_out : ∃ i_out : Fin v.left.length, i_out.1 < u.left.length ∧ i_out ∉ SL := by
        by_contra hall
        push Not at hall
        have hSL_eq : SL = Finset.univ.filter (fun i : Fin v.left.length => i.1 < u.left.length) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have hne : i ≠ iL := fun h => hiL_not (h ▸ hi)
            have hi_lt := i.2; simp [v, Word.lastLeft] at hi_lt
            have : i.1 ≠ u.left.length := fun h => hne (Fin.ext h)
            omega
          · exact fun hi => hall i hi
        have hsum_u : ∑ i ∈ SL, v.ρL i = u.total .left := by
          rw [hSL_eq]
          unfold Word.total
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa [Fin.ext_iff] using h)
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 (show u.left.length ≤ v.left.length by simp [v, Word.lastLeft])⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun i hi => by
              have hlt := (Finset.mem_filter.1 hi).2
              show ((u.left ++ [(-L, -2 - u.total .left)]).get i).2 = (u.left.get ⟨i.1, hlt⟩).2
              exact congrArg Prod.snd (List.getElem_append_left hlt))
        have := htot .left
        change ∑ i ∈ SL, v.ρL i ≤ -2 at hLthr
        linarith
      obtain ⟨i_out, hi_out_lt, hi_out_not⟩ := hex_out
      obtain ⟨i_in, hi_in⟩ := hSL_ne
      have hi_in_eq : a.toDrive.left v i_in T = a.W T := (Finset.mem_filter.1 hi_in).2
      have hcoll_in : rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_in) T = -a.W T := by
        have h1 := hVL_eq i_in; rw [hi_in_eq, limg] at h1
        change a.W T = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_in) T at h1
        linarith
      have hlt_out : -a.W T < rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_out) T := by
        have h1 := hVL_eq i_out
        have hle : a.toDrive.left v i_out T ≤ a.W T :=
          le_of_tendsto_of_tendsto (b := 𝓝[<] T) ((hfrz.2.1 .left i_out).tendsto T |>.mono_left nhdsWithin_le_nhds)
            (hW.tendsto T |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Iio T) =>
              hfp.vL_le_w (hTe ▸ ENNReal.coe_lt_coe.2 hs) i_out)
        have hne : a.toDrive.left v i_out T ≠ a.W T := fun h => hi_out_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hlt : a.toDrive.left v i_out T < a.W T := lt_of_le_of_ne hle hne
        rw [limg] at h1
        change a.toDrive.left v i_out T = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i_out) T at h1
        linarith
      have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 (Continuous.neg hW)
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) (neg_nonneg.2 (hvo.2.1 i_in)) hT0 hTe.le hcoll_in
      have halive := alive_of_lt_rightImg_at_contact (N1_1.generated_refl hg).1 (Continuous.neg hW)
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) (neg_nonneg.2 (hvo.2.1 i_in)) hT0 hTe.le
        hcoll_in hlt_out
      have hre_lt := htip.2.2.1 (-v.xL i_out) halive
      have hre_ge := htip.2.1
      have hre_refl : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
        show (-(starRingEnd ℂ) (a.η T)).re = -(a.η T).re; simp
      have him_refl : ((N1_1.reflStage a).η T).im = (a.η T).im := by
        show (-(starRingEnd ℂ) (a.η T)).im = (a.η T).im; simp
      have hxout_B : -v.xL i_out < B := by
        have hx_eq : v.xL i_out = u.xL ⟨i_out.1, hi_out_lt⟩ := by
          show ((u.left ++ [(-L, -2 - u.total .left)]).get i_out).1 = (u.left.get ⟨i_out.1, hi_out_lt⟩).1
          exact congrArg Prod.fst (List.getElem_append_left hi_out_lt)
        have hmem : v.xL i_out ∈ u.marks := hx_eq ▸ N14_1.mem_marks_left u ⟨i_out.1, hi_out_lt⟩
        have hb1 := hbu _ hmem
        rw [abs_of_nonpos (hvo.2.1 i_out)] at hb1
        exact hb1
      have hnorm : ‖a.η T‖ = -(a.η T).re := by
        have him0 : (a.η T).im = 0 := by linarith [htip.1, him_refl]
        have heq : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by simp [him0])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hre_ge, hre_refl, hvo.2.1 i_in])]
      linarith
    · -- Right threshold: identical on `a` directly!
      set SR := Finset.univ.filter (fun j : Fin v.right.length => a.toDrive.right v j T = a.W T)
      have hSR_ne : SR.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        change ∑ j ∈ SR, v.ρR j ≤ -2 at hRthr
        rw [hemp, Finset.sum_empty] at hRthr; norm_num at hRthr
      have hex_out : ∃ j_out : Fin v.right.length, j_out ∉ SR := by
        by_contra hall
        push Not at hall
        have hSR_u : SR = Finset.univ := Finset.eq_univ_iff_forall.2 hall
        have hsum_u : ∑ j ∈ SR, v.ρR j = u.total .right := by rw [hSR_u]; rfl
        have := htot .right
        change ∑ j ∈ SR, v.ρR j ≤ -2 at hRthr
        linarith
      obtain ⟨j_out, hj_out_not⟩ := hex_out
      obtain ⟨j_in, hj_in⟩ := hSR_ne
      have hj_in_eq : a.toDrive.right v j_in T = a.W T := (Finset.mem_filter.1 hj_in).2
      have hcoll_in : rightImg (fun s : ℝ => a.W s.toNNReal) (v.xR j_in) T = a.W T := by
        have h1 := hVR_eq j_in; rw [hj_in_eq] at h1; exact h1.symm
      have hlt_out : a.W T < rightImg (fun s : ℝ => a.W s.toNNReal) (v.xR j_out) T := by
        have h1 := hVR_eq j_out
        have hge : a.W T ≤ a.toDrive.right v j_out T :=
          le_of_tendsto_of_tendsto (b := 𝓝[<] T) (hW.tendsto T |>.mono_left nhdsWithin_le_nhds)
            ((hfrz.2.1 .right j_out).tendsto T |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Iio T) =>
              hfp.w_le_vR (hTe ▸ ENNReal.coe_lt_coe.2 hs) j_out)
        have hne : a.toDrive.right v j_out T ≠ a.W T := fun h => hj_out_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        change a.W T < rightImg a.realDriver (v.xR j_out) T
        rw [← h1]; exact lt_of_le_of_ne hge hne.symm
      have htip := N2_4Swallow.tip_at_contact hg.1 hW hW0 (hvo.2.2.2 j_in) hT0 hTe.le hcoll_in
      have halive := alive_of_lt_rightImg_at_contact hg.1 hW hW0 (hvo.2.2.2 j_in) hT0 hTe.le
        hcoll_in hlt_out
      have hre_lt := htip.2.2.1 (v.xR j_out) halive
      have hre_ge := htip.2.1
      have hxout_B : v.xR j_out < B := by
        have hb1 := hbu (u.xR j_out) (N14_1.mem_marks_right u j_out)
        rw [abs_of_nonneg (hu.1.2.2.2 j_out)] at hb1
        exact hb1
      have hnorm : ‖a.η T‖ = (a.η T).re := by
        have heq : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by simp [htip.1])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hre_ge, hvo.2.2.2 j_in])]
      linarith

/-- Almost every stage under `stageLaw k (u.lastLeft L)` satisfies the endpoint conclusion of
`endPoint_le_neg_L` whenever `0 < t < a.life < ⊤` and `∀ s ≥ t, B < ‖a.η s‖`. -/
theorem ae_endPoint_le_neg_L {k B L : ℝ} (hk : 0 < k) (hB : 0 < B) (hBL : B < L)
    {u : Word} (hu : u.ready) (hbu : Beyond u B) (htot : ∀ s, -2 < u.total s) :
    ∀ᵐ a ∂stageLaw k (u.lastLeft L),
      a.life < ⊤ → B < ‖a.η a.life.toNNReal‖ → ∃ x : ℝ, x ≤ -L ∧ a.endPoint = realPt x := by
  set v := u.lastLeft L
  have hL : 0 < L := hB.trans hBL
  have hvo : v.ordered := (lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)).1
  obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hvo
  obtain ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩ := hR
  -- Package the conclusion inside a measurable set using rational `t` and continuity flags
  let ContAll : Set Stage :=
    {a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
      decide (Continuous a.η) = true}
  have hContAll_m : MeasurableSet ContAll := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
      (measurableSet_singleton true)).inter
      ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true))
  have hend_m : Measurable fun a : Stage => PathMeasurable.endPt a :=
    PathMeasurable.measurable_endPt
  let BadEndM : Set Stage :=
    ContAllᶜ ∪ {a | a.life < ⊤ ∧ B < ‖value (PathMeasurable.endPt a)‖ ∧
      PathMeasurable.endPt a ∉ (realPt '' Iic (-L))}
  have hval_m : Measurable value := N1_1.measurable_value
  have hray_meas : MeasurableSet (realPt '' Iic (-L)) := by
    have heq : realPt '' Iic (-L) = ⋃ n : ℕ, realPt '' Icc (-L - (n : ℝ)) (-L) := by
      ext p; simp only [mem_image, mem_Iic, mem_iUnion, mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (-L - x)
        exact ⟨n, x, ⟨by linarith, hx⟩, rfl⟩
      · rintro ⟨n, x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.measurableSet
  have hBadM : MeasurableSet BadEndM :=
    hContAll_m.compl.union
      ((measurableSet_lt PathMeasurable.measurable_life measurable_const).inter
        ((measurableSet_lt measurable_const (hval_m.comp hend_m).norm).inter (hend_m hray_meas).compl))
  have hae_bad : ∀ᵐ a ∂stageLaw k v, a ∉ BadEndM := by
    rw [← hLaw.2]
    refine (ae_map_iff hXm.aemeasurable hBadM.compl).2 ?_
    filter_upwards [hfg, hE.2.2.2.2] with ω ⟨hfrz, hgen⟩ hp
    intro hbad
    have hηc : Continuous (X ω).η := N4_3Start.eta_continuous hgen
    have hcAll : X ω ∈ ContAll := ⟨decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true hηc⟩
    rcases hbad with hnc | ⟨hfin, hBval, hnot⟩
    · exact hnc hcAll
    · rw [PathMeasurable.endPt_eq hηc] at hBval hnot
      have h0 : (X ω).life ≠ 0 := fun h =>
        (lastLeft_ready hu hL (fun x hx => (hbu x hx).trans hBL)).2
          (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h)
      have hBη : B < ‖(X ω).η (X ω).life.toNNReal‖ := by
        unfold Stage.endPoint at hBval
        rw [if_neg hfin.ne] at hBval
        exact hBval
      obtain ⟨x, hxL, hend⟩ := endPoint_le_neg_L hB hBL hu hbu htot hgen hfrz hp h0 hfin hBη
      exact hnot ⟨x, hxL, hend.symm⟩
  filter_upwards [hae_bad] with a ha hfin hfar
  have hcAll : a ∈ ContAll := by by_contra h; exact ha (Or.inl h)
  have hηc : Continuous a.η := of_decide_eq_true hcAll.2
  have hBval : B < ‖value (PathMeasurable.endPt a)‖ := by
    rw [PathMeasurable.endPt_eq hηc]
    unfold Stage.endPoint; rw [if_neg hfin.ne]
    exact hfar
  have hmem : PathMeasurable.endPt a ∈ realPt '' Iic (-L) := by
    by_contra hnot; exact ha (Or.inr ⟨hfin, hBval, hnot⟩)
  obtain ⟨x, hxL, hend⟩ := hmem
  rw [PathMeasurable.endPt_eq hηc] at hend
  exact ⟨x, hxL, hend.symm⟩

theorem farEndpoint (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (ht : ∀ s, -2 < w.total s) (hL : Tendsto L atTop atTop)
    (hb : ∀ n, Beyond (v n) (L n)) (B : ℝ) (hB : Beyond w B) :
    ∀ᶠ n in atTop, ∀ᵐ c ∂stageLaw k ((v n).lastLeft (L n)),
      c.life < ⊤ → B < ‖c.η c.life.toNNReal‖ →
        ∃ x : ℝ, c.endPoint = realPt x ∧ x ≤ -(L n) := by
  have hB0 : 0 < B := by simpa using hB 0 (Set.mem_insert _ _)
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    simpa using congrArg List.length (hm.2.2.1 n s)
  have hpos : ∀ s, ∀ᶠ n in atTop, ∀ i ∈ Finset.range (w.atSide s).length,
      |position (v n) s i| < B := by
    intro s
    refine (eventually_all_finset _).2 (fun i hi => ?_)
    refine ((hm.2.2.2.2 s i).abs).eventually_lt_const (hB _ ?_)
    rw [Finset.mem_range] at hi
    cases s
    · have hi' : i < w.left.length := hi
      have : position w .left i = w.xL ⟨i, hi'⟩ := by
        unfold position
        rw [show w.atSide .left = w.left from rfl, List.getD_eq_getElem _ _ hi']
        rfl
      rw [this]; exact N14_1.mem_marks_left w ⟨i, hi'⟩
    · have hi' : i < w.right.length := hi
      have : position w .right i = w.xR ⟨i, hi'⟩ := by
        unfold position
        rw [show w.atSide .right = w.right from rfl, List.getD_eq_getElem _ _ hi']
        rfl
      rw [this]; exact N14_1.mem_marks_right w ⟨i, hi'⟩
  filter_upwards [hpos .left, hpos .right, hL.eventually_gt_atTop B] with n hl hr hLn
  have hbv : Beyond (v n) B := by
    intro x hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using hB0
    · have hi : (i : ℕ) < (w.atSide .left).length := hlen n .left ▸ i.2
      have h := hl i (Finset.mem_range.2 hi)
      have e : position (v n) .left i = (v n).xL i := by
        unfold position
        rw [show (v n).atSide .left = (v n).left from rfl, List.getD_eq_getElem _ _ i.2]
        rfl
      rwa [e] at h
    · have hi : (i : ℕ) < (w.atSide .right).length := hlen n .right ▸ i.2
      have h := hr i (Finset.mem_range.2 hi)
      have e : position (v n) .right i = (v n).xR i := by
        unfold position
        rw [show (v n).atSide .right = (v n).right from rfl, List.getD_eq_getElem _ _ i.2]
        rfl
      rwa [e] at h
  have htot : ∀ s, -2 < (v n).total s := fun s => by
    have h : ∀ u : Word, u.total s = ((u.atSide s).map Prod.snd).sum := fun u => by
      unfold Word.total
      simp only [List.get_eq_getElem]
      rw [Fin.sum_univ_fun_getElem]
    rw [h, hm.2.2.1 n s, ← h]; exact ht s
  filter_upwards [ae_endPoint_le_neg_L hk.1 hB0 hLn (hm.2.1 n) hbv htot] with c hc hfin hfar
  obtain ⟨x, hx, he⟩ := hc hfin hfar
  exact ⟨x, he, hx⟩

end IGBlueprint.Lib.N8_3
