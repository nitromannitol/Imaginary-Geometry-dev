import IGBlueprint.Lib.N7_3FinThin
import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N14_1Avoid

/-!
# Node 7.3: the end of a stage

`dies_of`: a simple stage whose word keeps the cumulatives above `-2` on the side opposite to `s` ends,
if it does so in finite time, on the ray of the side `s`, and there the threshold is reached.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2
open QuantumZipper (IsForwardSol)

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- The colliding group at a finite lifetime is a group of all marks up to one of them. -/
theorem group_of_threshold (h : IsForcePath xL xR ρL ρR w vL vR ζ) (hord : Monotone xR)
    (h0 : ∀ j, 0 ≤ xR j) (hwc : Continuous w) (hRc : ∀ j, Continuous (vR j)) {T : ℝ≥0} (hT : 0 < T)
    (hζ : (T : ℝ≥0∞) = ζ) (hS : (∑ j ∈ Finset.univ.filter (fun j => vR j T = w T), ρR j) ≤ -2) :
    ∃ x, 0 ≤ x ∧ (∑ j ∈ Finset.univ.filter (fun j => xR j ≤ x), ρR j) ≤ -2 := by
  have hlt : ∀ s : ℝ≥0, s < T → (s : ℝ≥0∞) < ζ := fun s hs => hζ ▸ ENNReal.coe_lt_coe.2 hs
  have hge : ∀ j, w T ≤ vR j T := fun j =>
    N2_7Run.le_at hwc (hRc j) hT fun s hs => h.w_le_vR (hlt s hs) j
  have hmon : ∀ i j, i ≤ j → vR i T ≤ vR j T := fun i j hij =>
    N2_7Run.le_at (hRc i) (hRc j) hT fun s hs => h.monotone_vR (hlt s hs) hij
  set J := Finset.univ.filter (fun j => vR j T = w T) with hJ
  have hne : J.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty] at hS
    norm_num at hS
  obtain ⟨m, hm, hmax⟩ := J.exists_max_image id hne
  have hmT : vR m T = w T := (Finset.mem_filter.1 hm).2
  refine ⟨xR m, h0 m, ?_⟩
  have he : Finset.univ.filter (fun j => xR j ≤ xR m) = J := by
    ext j
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      rcases le_total j m with h1 | h1
      · exact le_antisymm ((hmon j m h1).trans hmT.le) (hge j)
      · have h2 : vR m 0 = vR j 0 := by rw [h.vR_zero, h.vR_zero]; exact le_antisymm (hord h1) hj
        have h3 : vR m T = vR j T := by
          refine N42_1Fin.eq_upto (hRc m) (hRc j) (T := ζ) (fun s hs => ?_) hT hζ.le
          exact (h.vR_eq_of_eq bot_le hs h1 h2.symm).symm
        rw [← h3, hmT]
    · intro hj
      exact hord (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  rw [he]
  exact hS

/-- A mark swallowed at the lifetime. -/
theorem swallowed_of_threshold (h : IsForcePath xL xR ρL ρR w vL vR ζ) (hwc : Continuous w)
    (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j)) {T : ℝ≥0} (hT : 0 < T)
    (hζ : (T : ℝ≥0∞) = ζ) (hS : (∑ j ∈ Finset.univ.filter (fun j => vR j T = w T), ρR j) ≤ -2) :
    ∃ x : ℝ, 0 < x ∧ (∀ v : ℝ≥0, v < T → ∃ u, IsForwardSol (fun r : ℝ => w r.toNNReal) (x : ℂ) v u) ∧
      ¬ ∃ u, IsForwardSol (fun r : ℝ => w r.toNNReal) (x : ℂ) T u := by
  have hc : Continuous (fun s => (w s, fun i => vL i s, fun i => vR i s)) :=
    hwc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
  have hlim : Tendsto (fun s => (w s, fun i => vL i s, fun i => vR i s)) (𝓝[<] T)
      (𝓝 (w T, fun i => vL i T, fun i => vR i T)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨m, hgap, hmT⟩ := h.exists_gapR_of_tendsto hT hζ hlim hS
  have hsol : ∀ r : ℝ, r < T → IsForwardSol (fun r : ℝ => w r.toNNReal) (xR m : ℂ) r
      (IsForcePath.gapR vR w m) := fun r hr => h.isForwardSol_gapR hζ hgap (fun _ _ _ => rfl) hr
  refine ⟨xR m, ?_, fun v hv => ⟨_, hsol v (NNReal.coe_lt_coe.2 hv)⟩, ?_⟩
  · have := hgap 0 hT
    rwa [h.w_zero, h.vR_zero] at this
  · refine IsForcePath.not_exists_isForwardSol_of_tendsto hT hsol ?_
    have hc2 : Continuous (IsForcePath.gapR vR w m) := by
      unfold IsForcePath.gapR
      exact Complex.continuous_ofReal.comp (((hRc m).comp continuous_real_toNNReal).sub
        (hwc.comp continuous_real_toNNReal))
    have h1 := (hc2.tendsto (T : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ico (0 : ℝ) T))
    have h2 : IsForcePath.gapR vR w m (T : ℝ) = 0 := by
      unfold IsForcePath.gapR
      rw [Real.toNNReal_coe]
      have : vR m T = w T := hmT
      simp [this]
    rwa [h2] at h1

end Path

variable {k : ℝ} {w : Word} {a : Stage} {b : ℝ≥0 → ℝ}

theorem ordered_neg (hw : w.ordered) : Monotone (-w.xL) ∧ ∀ j, 0 ≤ (-w.xL) j :=
  ⟨fun _ _ hij => neg_le_neg (hw.1 hij), fun i => neg_nonneg.2 (hw.2.1 i)⟩

/-- **The end of a stage.** -/
theorem dies_of {s : Side} (hw : w.ready)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hF : Facts w a) (hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r) (hl : a.life < ⊤) :
    0 < a.life ∧ Dies s w a := by
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hF.frozen.1
  set T := a.life.toNNReal with hTdef
  have hζ : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
  have hpos : 0 < a.life := by
    refine pos_iff_ne_zero.2 fun h0 => hw.2 ?_
    exact hfp.threshold_of_eq_zero h0
  have hT : 0 < T := by
    rw [← hζ] at hpos
    exact ENNReal.coe_pos.1 hpos
  have hLc : ∀ i, Continuous fun t => a.toDrive.left w i t := fun i => hF.frozen.2.1 .left i
  have hRc : ∀ j, Continuous fun t => a.toDrive.right w j t := fun j => hF.frozen.2.1 .right j
  have hlim : Tendsto (fun s => (a.W s, fun i => a.toDrive.left w i s, fun i => a.toDrive.right w i s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left w i T, fun i => a.toDrive.right w i T)) := by
    have hc : Continuous (fun s => (a.W s, fun i => a.toDrive.left w i s,
        fun i => a.toDrive.right w i s)) :=
      hWc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hthr := hfp.threshold_of_tendsto hT hζ hlim
  have hfp' := hp.reflect.isForcePath
  have hord' := ordered_neg hw.1
  -- a record at the lifetime on the side `s`
  have key : N2_8.NewRecord a s T := by
    have hsw : ∀ (s' : Side) (x : ℝ), x ∈ s'.ray → (∀ v : ℝ≥0, v < T → a.toDrive.exposed x v) →
        ¬ a.toDrive.exposed x T → N2_8.NewRecord a s' T := fun s' x hx h1 h2 =>
      (hF.simple.2.2 s' x hx T ⟨hT.ne', hζ.le, h2, h1⟩).1
    have hR : (∑ j ∈ Finset.univ.filter (fun j => a.toDrive.right w j T = a.W T), w.ρR j) ≤ -2 →
        N2_8.NewRecord a .right T ∧ ∃ x, 0 ≤ x ∧ w.cum .right x ≤ -2 := fun hS => by
      obtain ⟨x, hx, h1, h2⟩ := swallowed_of_threshold hfp hWc hLc hRc hT hζ hS
      obtain ⟨y, hy, h3⟩ := group_of_threshold hfp hw.1.2.2.1 hw.1.2.2.2 hWc hRc hT hζ hS
      refine ⟨hsw .right x (by simpa [Side.ray, Side.sign] using hx) h1 h2, y, hy, ?_⟩
      rw [N5_1End.cum_right_eq w hw.1]
      exact h3
    have hL : (∑ i ∈ Finset.univ.filter (fun i => a.toDrive.left w i T = a.W T), w.ρL i) ≤ -2 →
        N2_8.NewRecord a .left T ∧ ∃ x, 0 ≤ x ∧ w.cum .left x ≤ -2 := fun hS => by
      have hS' : (∑ i ∈ Finset.univ.filter (fun i => -a.toDrive.left w i T = -a.W T), w.ρL i) ≤ -2 := by
        simpa only [neg_inj] using hS
      obtain ⟨x, hx, h1, h2⟩ := swallowed_of_threshold hfp' hWc.neg (fun i => (hRc i).neg)
        (fun i => (hLc i).neg) hT hζ hS'
      obtain ⟨y, hy, h3⟩ := group_of_threshold hfp' hord'.1 hord'.2 hWc.neg (fun i => (hLc i).neg)
        hT hζ hS'
      have hxe : (x : ℝ) = - -x := (neg_neg x).symm
      refine ⟨hsw .left (-x) ?_ (fun v hv => ?_) (fun h => h2 ?_), y, hy, ?_⟩
      · simpa [Side.ray, Side.sign] using hx
      · refine (N15_2.exposed_negDrive a.toDrive (-x) v).1 ?_
        rw [neg_neg]
        exact h1 v hv
      · have h4 := (N15_2.exposed_negDrive a.toDrive (-x) T).2 h
        rw [neg_neg] at h4
        exact h4
      · have h4 : w.cum .left y = ∑ i : Fin w.left.length, if |w.xL i| ≤ y then w.ρL i else 0 := rfl
        rw [h4, ← Finset.sum_filter]
        refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h3
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
        rw [abs_of_nonpos (hw.1.2.1 i)]
    rcases hthr with h | h
    · obtain ⟨h1, x, hx, h2⟩ := hL h
      cases s
      · exact h1
      · exact absurd h2 (not_le.2 (hopp x hx))
    · obtain ⟨h1, x, hx, h2⟩ := hR h
      cases s
      · exact absurd h2 (not_le.2 (hopp x hx))
      · exact h1
  have him : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by rw [key.1]; simp)
  have hrw : Continuous a.toDrive.realDriver := hWc.comp continuous_real_toNNReal
  refine ⟨hpos, hT, fun t ht => (hF.frozen.2.2.2 t ?_).1, ⟨(a.η T).re, key.2.1, him⟩,
    fun u hu he => ?_, fun j => ?_, fun i => ?_, fun hr => ?_⟩
  · rw [← hζ]; exact ENNReal.coe_le_coe.2 ht
  · have h1 := key.2.2 u hu (by rw [he, key.1])
    rw [he] at h1
    exact lt_irrefl _ h1
  · have hc : Continuous fun s : ℝ≥0 =>
        MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) s :=
      (MartChar.RealFlow.continuousOn_rightImg hrw _).comp_continuous
        NNReal.continuous_coe fun s => s.coe_nonneg
    exact N42_1Fin.eq_upto (hRc j) hc
      (fun s hs => N42_1Fin.right_img hWc hF.zero hF.trans hs j) hT hζ.le
  · have hc : Continuous fun s : ℝ≥0 =>
        -MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
      ((MartChar.RealFlow.continuousOn_rightImg hrw.neg _).comp_continuous
        NNReal.continuous_coe fun s => s.coe_nonneg).neg
    exact N42_1Fin.eq_upto (hLc i) hc
      (fun s hs => N42_1Fin.left_img hWc hF.trans hs i) hT hζ.le
  · rw [N15_1M.ready_reword_iff] at hr
    refine hr.2 ?_
    rcases hthr with h | h
    · refine Or.inl (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact Iff.rfl
    · refine Or.inr (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
      exact Iff.rfl

theorem finish_eq (hg : a.generated) : a.path.finish =
    if a.life = ⊤ then pole else pt (a.η a.life.toNNReal) := N6_3Fin.path_finish_eq hg

theorem site_of_mark (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∈ w.marks) :
    x ∈ w.sites s := by
  have hx' : 0 < s.sign * x := hx
  rcases N6_4Fin.mem_marks.1 hm with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · simp at hx'
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
    have h1 : p.1 ≤ 0 := by rw [← hi]; exact hw.2.1 i
    cases s
    · exact ⟨p.2, hp⟩
    · simp only [Side.sign, one_mul] at hx'
      exact absurd hx' (not_lt.2 h1)
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
    have h1 : 0 ≤ p.1 := by rw [← hi]; exact hw.2.2.2 i
    cases s
    · simp only [Side.sign, neg_mul, one_mul] at hx'
      exact absurd h1 (not_le.2 (by linarith))
    · exact ⟨p.2, hp⟩

/-- **A stage of a run fits**, when the cumulatives on the side opposite to `s` stay above `-2` and
the path misses the open ray of that side up to its marks. -/
theorem fit_of {s : Side} (hw : w.ready)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hF : Facts w a) (hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r)
    (h1 : Disjoint a.path.realTrace (s.opp.ray \ w.marks))
    (h2 : ∀ s, ∀ x ∈ w.sites s, x ∈ s.ray → realPt x ∈ a.path.trace → a.path.finish = realPt x) :
    0 < a.life ∧ Fit s w a := by
  have hd : a.life < ⊤ → 0 < a.life ∧ Dies s w a := dies_of hw hp hF hopp
  have hpos : 0 < a.life := by
    rcases eq_or_ne a.life ⊤ with hl | hl
    · rw [hl]; exact ENNReal.coe_lt_top
    · exact (hd (lt_top_iff_ne_top.2 hl)).1
  refine ⟨hpos, hF.frozen.1, hF.zero, hF.gen, ?_, ?_, path_thin hF.gen hF.frozen.1 hF.zero hF.simple,
    fun hl => (hd hl).2⟩
  · exact path_simple hF.gen hF.simple hpos fun hl => (hd (lt_top_iff_ne_top.2 hl)).2.first
  · refine Set.disjoint_left.2 ?_
    rintro _ hm ⟨x, hx, rfl⟩
    by_cases hxm : x ∈ w.marks
    · have h4 := h2 s.opp x (site_of_mark hw.1 hx hxm) hx hm
      rw [finish_eq hF.gen] at h4
      split_ifs at h4 with hl
      · exact OnePoint.coe_ne_infty _ h4.symm
      · obtain ⟨y, hy, hy'⟩ := (hd (lt_top_iff_ne_top.2 hl)).2.land
        rw [hy'] at h4
        have h5 : y = x := realPt_inj h4
        have h6 : 0 < s.opp.sign * x := hx
        rw [sign_opp, ← h5] at h6
        linarith
    · exact Set.disjoint_left.1 h1 hm ⟨hx, hxm⟩

end IGBlueprint.Lib.N7_3Fin
