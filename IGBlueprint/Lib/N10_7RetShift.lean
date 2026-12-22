import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.StageMarkovM2
import IGBlueprint.Lib.StrongMarkovStage
import IGBlueprint.Lib.StrongMarkovConcat
import InteractingSLE.Spec.Zhan.ConstDriftTraceRs

/-!
# The restarted curve at a random time, for a stage of finite or infinite lifetime

After a time `T` before the lifetime, the tips of the shifted driver form the generating trace of
the shifted driver on the whole remaining lifetime, and the drive reconstructed from the shifted
history carries exactly this trace. No assumption of infinite lifetime is made.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov
open InteractingSLE.Zhan (shiftTip)

/-! ### Convergence from a totally disconnected fibre -/

/-- A path with connected tails in a compact space, whose image converges and whose limit has a
totally disconnected fibre, converges. -/
theorem tendsto_of_fibre {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LinearOrder ι] [Nonempty ι] {γ : ι → X}
    (hconn : ∀ u, IsPreconnected (γ '' Ici u)) {F : X → Y} {C : Set X} (hC : IsClosed C)
    (hγC : ∀ s, γ s ∈ C) (hF : ContinuousOn F C) {y : Y} (hFy : Tendsto (F ∘ γ) atTop (𝓝 y))
    (htd : IsTotallyDisconnected (C ∩ F ⁻¹' {y})) :
    ∃ p ∈ C, F p = y ∧ Tendsto γ atTop (𝓝 p) := by
  set A : ι → Set X := fun u => closure (γ '' Ici u) with hA
  have hAanti : ∀ u v : ι, u ≤ v → A v ⊆ A u := fun u v h =>
    closure_mono (image_mono (Ici_subset_Ici.2 h))
  have hdir : Directed (· ⊇ ·) A := fun u v =>
    ⟨max u v, hAanti _ _ (le_max_left _ _), hAanti _ _ (le_max_right _ _)⟩
  have hAne : ∀ u, (A u).Nonempty := fun u =>
    ⟨γ u, subset_closure (mem_image_of_mem _ (self_mem_Ici))⟩
  have hAc : ∀ u, IsClosed (A u) := fun u => isClosed_closure
  set K := ⋂ u, A u with hK
  have hKc : IsClosed K := isClosed_iInter hAc
  have hKne : K.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hAne
      (fun u => (hAc u).isCompact) hAc
  have hAC : ∀ u, A u ⊆ C := fun u =>
    closure_minimal (by rintro _ ⟨s, -, rfl⟩; exact hγC s) hC
  have hKC : K ⊆ C := (iInter_subset _ (Classical.arbitrary ι)).trans (hAC _)
  have hcl : ∀ p ∈ K, MapClusterPt p atTop γ := by
    intro p hp
    rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [frequently_atTop]
    intro u
    obtain ⟨z, hz, v, hv, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hp u) s hs
    exact ⟨v, hv, hz⟩
  have hFK : ∀ p ∈ K, F p = y := by
    intro p hp
    have h1 : NeBot (𝓝 p ⊓ map γ atTop) := hcl p hp
    have h2 : Tendsto F (𝓝 p ⊓ map γ atTop) (𝓝 (F p)) := by
      refine (hF p (hKC hp)).mono_left (le_inf inf_le_left (inf_le_right.trans ?_))
      exact le_principal_iff.2 (mem_map.2 (Eventually.of_forall hγC))
    have h3 : Tendsto F (𝓝 p ⊓ map γ atTop) (𝓝 y) :=
      (tendsto_map'_iff.2 hFy).mono_left inf_le_right
    exact tendsto_nhds_unique h2 h3
  have hKpre : IsPreconnected K := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hKc]
    intro a b ha hb hab hdis
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation ha hb hdis
    have hex : ∃ u, A u ⊆ U ∪ V := by
      by_contra h
      push Not at h
      have hne : ∀ u, (A u \ (U ∪ V)).Nonempty := fun u => by
        obtain ⟨x, hx, hx'⟩ := not_subset.1 (h u)
        exact ⟨x, hx, hx'⟩
      have hcl' : ∀ u, IsClosed (A u \ (U ∪ V)) := fun u => (hAc u).sdiff (hU.union hV)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun u => A u \ (U ∪ V))
        (fun u v => ⟨max u v, sdiff_subset_sdiff_left (hAanti _ _ (le_max_left _ _)),
          sdiff_subset_sdiff_left (hAanti _ _ (le_max_right _ _))⟩) hne
        (fun u => (hcl' u).isCompact) hcl'
      have hxK : x ∈ K := mem_iInter.2 fun u => (mem_iInter.1 hx u).1
      have := (mem_iInter.1 hx (Classical.arbitrary ι)).2
      exact this ((hab hxK).imp (fun h => haU h) (fun h => hbV h))
    obtain ⟨u, hu⟩ := hex
    have hpre : IsPreconnected (A u) := (hconn u).closure
    have hKA : K ⊆ A u := iInter_subset _ u
    rcases hpre.subset_or_subset hU hV hUV hu with h | h
    · left
      intro x hx
      rcases hab hx with h' | h'
      · exact h'
      · exact (hUV.le_bot ⟨h (hKA hx), hbV h'⟩).elim
    · right
      intro x hx
      rcases hab hx with h' | h'
      · exact (hUV.le_bot ⟨haU h', h (hKA hx)⟩).elim
      · exact h'
  have hKsub : K.Subsingleton :=
    htd K (fun p hp => ⟨hKC hp, hFK p hp⟩) hKpre
  obtain ⟨p, hp⟩ := hKne
  refine ⟨p, hKC hp, hFK p hp, ?_⟩
  refine isCompact_univ.le_nhds_of_unique_clusterPt (by simp) fun x _ hx => ?_
  refine hKsub (mem_iInter.2 fun u => ?_) hp
  exact isClosed_closure.mem_of_frequently_of_tendsto
    (b := 𝓝 x ⊓ map γ atTop) (f := id)
    (by
      have : NeBot (𝓝 x ⊓ map γ atTop) := hx
      refine Eventually.frequently (mem_inf_of_right (mem_map.2 ?_))
      exact mem_of_superset (Ici_mem_atTop u) fun v hv =>
        subset_closure (mem_image_of_mem _ hv))
    (tendsto_id.mono_left inf_le_left)

/-! ### The trace of the shifted driver on the whole remaining lifetime -/

/-- **The restarted trace.** The tips of the shifted driver extend to a continuous generating trace
of the shifted driver for the whole remaining lifetime, and the unzipping map carries it onto the
rest of the original trace. -/
theorem restart_trace {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) :
    ∃ η' : ℝ≥0 → ℂ, IsGeneratingTrace (Sec7.shiftNN a.W T) (a.life - T) η' ∧ Continuous η' ∧
      (∀ s, 0 ≤ (η' s).im) ∧
      (∀ s : ℝ≥0, a.life - T ≤ (s : ℝ≥0∞) → η' s = η' (a.life - T).toNNReal) ∧
      (a.life - T = ⊤ → Tendsto (pt ∘ η') atTop (𝓝 pole)) ∧
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life - T →
        η' s = shiftTip a.W T s ∧ extendFrom QuantumZipper.H (a.unzip T) (η' s) = a.η (T + s) := by
  set L : ℝ≥0∞ := a.life - T with hL
  have hL0 : 0 < L := tsub_pos_of_lt hT
  have hTL : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → ((T + s : ℝ≥0) : ℝ≥0∞) < a.life := by
    intro s hs
    rw [ENNReal.coe_add]
    exact (lt_tsub_iff_left.1 hs)
  set γ : ℝ≥0 → ℂ := fun s => shiftTip a.W T s with hγ
  have hgen : ∀ u : ℝ≥0, (u : ℝ≥0∞) < L →
      IsGeneratingTrace (Sec7.shiftNN a.W T) u γ := fun u hu =>
    Zhan.isGeneratingTrace_shiftTip hg.1 hW.continuousOn hW0 (hTL u hu)
  have hshc : Continuous (Sec7.shiftNN a.W T) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hsh0 : Sec7.shiftNN a.W T 0 = 0 := Sec7.shiftNN_zero a.W T
  have hbetween : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → ∃ u : ℝ≥0, s < u ∧ (u : ℝ≥0∞) < L := by
    intro s hs
    obtain ⟨u, hsu, huL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    exact ⟨u, by exact_mod_cast hsu, huL⟩
  have hγcont : ContinuousOn γ {s : ℝ≥0 | (s : ℝ≥0∞) < L} := by
    intro s hs
    obtain ⟨u, hsu, huL⟩ := hbetween s hs
    have h := (hgen u huL).2.1
    have hmem : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (u : ℝ≥0∞)} ∈ 𝓝 s :=
      mem_of_superset (Iio_mem_nhds hsu) fun t ht => ENNReal.coe_le_coe.2 (le_of_lt ht)
    exact (h.continuousAt hmem).continuousWithinAt
  have hγim : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → 0 ≤ (γ s).im := fun s hs =>
    StageLaw.im_nonneg_of_isGeneratingTrace (hgen s hs) hshc.continuousOn hsh0 le_rfl
  have hunzip : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L →
      extendFrom QuantumZipper.H (a.unzip T) (γ s) = a.η (T + s) := fun s hs =>
    StageMarkov.stage_extendFrom_shiftTip hg hW hW0 (hTL s hs)
  -- the unzipping chart
  obtain ⟨r, V, γV, hr, hVc, hV0, hVγ, hVe, -⟩ := N4_6Zip.exists_global_prefix hg hW hW0 hT
  set F := N6_3Inv.uzChart V T with hFdef
  have hinv : QuantumZipper.fwdMapInv V T = a.unzip T :=
    fwdMapInv_eq_of_eqOn T.coe_nonneg hr hVe
  have hFc : Continuous F := N6_3Inv.continuous_uzChart hVγ hVc hV0 (by exact_mod_cast hT0)
  have hFpt : ∀ z : ℂ, 0 ≤ z.im → F (pt z) = pt (extendFrom QuantumZipper.H (a.unzip T) z) := by
    intro z hz
    change pt (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V T) (N6_3Inv.foldI z)) = _
    rw [show N6_3Inv.foldI z = z from Complex.ext rfl (abs_of_nonneg hz), hinv]
  have hFpole : F pole = pole := rfl
  have hfib : ∀ y : Sph, IsTotallyDisconnected (closure half ∩ F ⁻¹' {y}) := by
    intro y
    have h := N4_6Zip.zipChart_fibres hT0 hVγ hVc hV0 hr hVe y
    have he := (N4_6Zip.zipChart_of_global hT0 hVγ hVc hV0 hr hVe).2
    have heq : closure half ∩ F ⁻¹' {y} = closure half ∩ a.zipChart T ⁻¹' {y} := by
      ext p
      refine and_congr_right fun hp => ?_
      show F p = y ↔ a.zipChart T p = y
      rw [he hp]
    rw [heq]
    exact h
  -- convergence at the end of the lifetime
  set D := {s : ℝ≥0 // (s : ℝ≥0∞) < L} with hD
  have : Nonempty D := ⟨⟨0, by simpa using hL0⟩⟩
  set y : Sph := a.endPoint with hy
  have hlim : Tendsto (fun s : D => pt (a.η (T + s.1))) atTop (𝓝 y) := by
    by_cases htop : a.life = ⊤
    · have hLtop : L = ⊤ := by rw [hL, htop, ENNReal.top_sub_coe]
      have hval : Tendsto (fun s : D => T + s.1) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun b => ⟨⟨b, by rw [hLtop]; exact ENNReal.coe_lt_top⟩,
          fun s hs => ?_⟩
        exact le_trans (show b ≤ s.1 from hs) le_add_self
      rw [show y = pole from if_pos htop]
      exact (hg.2.2.2 htop).comp hval
    · set l := a.life.toNNReal with hl
      have hal : a.life = (l : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      have hTl : T < l := by
        have := hT
        rw [hal] at this
        exact_mod_cast this
      have hLl : L = ((l - T : ℝ≥0) : ℝ≥0∞) := by rw [hL, hal, ENNReal.coe_sub]
      have hval : Tendsto (fun s : D => s.1) atTop (𝓝 (l - T)) := by
        refine tendsto_atTop_isLUB (fun _ _ h => h) ?_
        have hr' : range (fun s : D => s.1) = Iio (l - T) := by
          ext s
          constructor
          · rintro ⟨x, rfl⟩
            have : (x.1 : ℝ≥0∞) < L := x.2
            exact ENNReal.coe_lt_coe.1 (lt_of_lt_of_eq this hLl)
          · intro hs
            exact ⟨⟨s, lt_of_lt_of_eq (ENNReal.coe_lt_coe.2 hs) hLl.symm⟩, rfl⟩
        rw [hr']
        exact isLUB_Iio
      have hsum : Tendsto (fun s : D => T + s.1) atTop (𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}] l) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => (hTL s.1 s.2).le⟩
        have := hval.const_add T
        rwa [add_tsub_cancel_of_le hTl.le] at this
      have hηl : ContinuousWithinAt a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} l :=
        hg.1.2.1 l (by rw [mem_setOf_eq, hal])
      rw [show y = pt (a.η l) from if_neg htop]
      exact (OnePoint.continuous_coe.tendsto _).comp (hηl.tendsto.comp hsum)
  have hpt : ∀ s : D, pt (γ s.1) ∈ closure half := fun s => pt_mem_closure_half' (hγim _ s.2)
  have hFlim : Tendsto (F ∘ fun s : D => pt (γ s.1)) atTop (𝓝 y) := by
    refine hlim.congr fun s => ?_
    show _ = F (pt (γ s.1))
    rw [hFpt _ (hγim _ s.2), hunzip _ s.2]
  have hconn : ∀ u : D, IsPreconnected ((fun s : D => pt (γ s.1)) '' Ici u) := by
    intro u
    have himg : (fun s : D => pt (γ s.1)) '' Ici u =
        (fun s => pt (γ s)) '' {s : ℝ≥0 | u.1 ≤ s ∧ (s : ℝ≥0∞) < L} := by
      ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.1, ⟨hs, s.2⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hsL⟩, rfl⟩
        exact ⟨⟨s, hsL⟩, hs, rfl⟩
    rw [himg]
    have hord : OrdConnected {s : ℝ≥0 | u.1 ≤ s ∧ (s : ℝ≥0∞) < L} :=
      ⟨fun x hx z hz w hw => ⟨hx.1.trans hw.1,
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hw.2) hz.2⟩⟩
    exact hord.isPreconnected.image _
      (OnePoint.continuous_coe.comp_continuousOn (hγcont.mono fun s hs => hs.2))
  obtain ⟨p, hpC, hFp, hptlim⟩ := tendsto_of_fibre hconn isClosed_closure hpt hFc.continuousOn
    hFlim (hfib y)
  -- the limit point in the plane, and the extended trace
  have hq : ∃ q : ℂ, 0 ≤ q.im ∧ ∀ U ∈ 𝓝 q, L ≠ ⊤ → ∃ u : D, ∀ s : D, u ≤ s → γ s.1 ∈ U := by
    by_cases htop : a.life = ⊤
    · exact ⟨0, by simp, fun U _ h => (h (by rw [hL, htop, ENNReal.top_sub_coe])).elim⟩
    · have hyv : y = pt (a.η a.life.toNNReal) := if_neg htop
      rcases N1_1.mem_cl_cases hpC with h | ⟨q, hq, h⟩
      · rw [h, hFpole, hyv] at hFp
        exact (OnePoint.infty_ne_coe _ hFp).elim
      · refine ⟨q, hq, fun U hU _ => ?_⟩
        rw [h] at hptlim
        have : Tendsto (fun s : D => γ s.1) atTop (𝓝 q) :=
          OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 hptlim
        exact eventually_atTop.1 (this hU)
  obtain ⟨q, hqim, hqlim⟩ := hq
  set η' : ℝ≥0 → ℂ := fun s => if (s : ℝ≥0∞) < L then γ s else q with hη'
  have heq : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → η' s = γ s := fun s hs => if_pos hs
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < L} := isOpen_Iio.preimage ENNReal.continuous_coe
  have hcont : Continuous η' := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : (s : ℝ≥0∞) < L
    · have hmem := hopen.mem_nhds hs
      exact (hγcont.continuousAt hmem).congr
        (Filter.eventuallyEq_of_mem hmem fun t ht => (heq t ht).symm)
    · have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.1 hs)
      have hsq : η' s = q := if_neg hs
      show Tendsto η' (𝓝 s) (𝓝 (η' s))
      rw [hsq]
      intro U hU
      obtain ⟨u, hu⟩ := hqlim U hU hLtop
      have hus : u.1 < s := by
        have : (u.1 : ℝ≥0∞) < s := lt_of_lt_of_le u.2 (not_lt.1 hs)
        exact_mod_cast this
      refine mem_map.2 (mem_of_superset (Ioi_mem_nhds hus) fun t ht => ?_)
      show η' t ∈ U
      by_cases htL : (t : ℝ≥0∞) < L
      · rw [heq t htL]
        exact hu ⟨t, htL⟩ (le_of_lt (show u.1 < t from ht))
      · rw [show η' t = q from if_neg htL]
        exact mem_of_mem_nhds hU
  refine ⟨η', ⟨?_, hcont.continuousOn, fun t ht => ?_⟩, hcont, fun s => ?_, fun s hs => ?_,
    fun htop => ?_, fun s hs => ⟨heq s hs, by rw [heq s hs]; exact hunzip s hs⟩⟩
  · rw [heq 0 (by simpa using hL0)]
    exact (hgen 0 (by simpa using hL0)).1
  · obtain ⟨u, htu, huL⟩ := hbetween t ht
    have h := (hgen u huL).2.2 t (ENNReal.coe_lt_coe.2 htu)
    have himg : η' '' Icc 0 t = γ '' Icc 0 t :=
      image_congr fun s hs => heq s (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.2) ht)
    rwa [himg]
  · by_cases hs : (s : ℝ≥0∞) < L
    · rw [heq s hs]; exact hγim s hs
    · rw [show η' s = q from if_neg hs]; exact hqim
  · have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
    have h1 : ¬ (s : ℝ≥0∞) < L := not_lt.2 hs
    have h2 : ¬ ((L.toNNReal : ℝ≥0) : ℝ≥0∞) < L := by
      rw [ENNReal.coe_toNNReal hLtop]; exact lt_irrefl _
    rw [show η' s = q from if_neg h1, show η' L.toNNReal = q from if_neg h2]
  · have htop' : a.life = ⊤ := by
      by_contra h
      have : L ≠ ⊤ := ne_top_of_le_ne_top h tsub_le_self
      exact this htop
    have hyv : y = pole := if_pos htop'
    have hp : p = pole := by
      rcases N1_1.mem_cl_cases hpC with h | ⟨z, hz, h⟩
      · exact h
      · rw [h, hFpt z hz, hyv] at hFp
        exact (OnePoint.coe_ne_infty _ hFp).elim
    rw [hp] at hptlim
    intro U hU
    obtain ⟨u, hu⟩ := eventually_atTop.1 (hptlim hU)
    refine mem_map.2 (mem_of_superset (Ici_mem_atTop u.1) fun t ht => ?_)
    have htL : (t : ℝ≥0∞) < L := by rw [htop]; exact ENNReal.coe_lt_top
    show pt (η' t) ∈ U
    rw [heq t htL]
    exact hu ⟨t, htL⟩ ht

/-! ### The drive of the restarted history -/

/-- The drive of the history restarted at a time before the lifetime. -/
theorem drive_restart (w : Word) (t : ℝ≥0) {a : Stage} (ha : a ∈ ContStage)
    (ht : (t : ℝ≥0∞) < a.life) :
    (N2_1.Ψ w (cSh w (fun _ => t) a)).life = a.life - t ∧
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life - t →
        (N2_1.Ψ w (cSh w (fun _ => t) a)).W s = Sec7.shiftNN a.W t s := by
  set x := cSh w (fun _ => t) a with hx
  have hx1 : x.1 = a.life - t := rfl
  set L : ℝ≥0∞ := a.life - t with hL
  have hL0 : L ≠ 0 := (tsub_pos_of_lt ht).ne'
  have hcW : cW a = a.W := funext fun r => if_pos ha
  set f : ℝ≥0 → ℝ := fun s => (N2_1.hval x s).1 with hf
  have hsh : Continuous (Sec7.shiftNN a.W t) :=
    (ha.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have hfs : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → f s = Sec7.shiftNN a.W t s := by
    intro s hs
    set G : ℝ≥0 → ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) := fun r =>
      (cW a (t + r) - cW a t, fun i => cV .left i.val a (t + r) - cW a t,
        fun j => cV .right j.val a (t + r) - cW a t) with hG
    have hsh' : Continuous fun r : ℝ≥0 => t + r := continuous_const.add continuous_id
    have hGc : Continuous G :=
      ((continuous_cW a).comp hsh' |>.sub continuous_const).prodMk
        ((continuous_pi fun i => ((continuous_cV _ _ a).comp hsh').sub continuous_const).prodMk
          (continuous_pi fun j => ((continuous_cV _ _ a).comp hsh').sub continuous_const))
    have hlim := InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic s
    have h : N2_1.hval x s = G s := by
      unfold N2_1.hval
      refine Tendsto.limUnder_eq (((hGc.tendsto s).comp hlim).congr' ?_)
      have hopen : IsOpen {r : ℝ≥0 | (r : ℝ≥0∞) < L} := isOpen_Iio.preimage ENNReal.continuous_coe
      filter_upwards [hlim.eventually (hopen.mem_nhds hs)] with n hn
      show G _ = (if _ < a.life - (t : ℝ≥0∞) then _ else 0)
      rw [if_pos hn]
    show (N2_1.hval x s).1 = _
    rw [h]
    show cW a (t + s) - cW a t = a.W (t + s) - a.W t
    rw [hcW]
  have hfrz : ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → StageLaw.frzPath 0 L f s = Sec7.shiftNN a.W t s := by
    have hval : ∀ g : ℝ≥0 → ℝ, Continuous g → (∀ s : ℝ≥0, (s : ℝ≥0∞) < L →
        g s = Sec7.shiftNN a.W t s) → StageLaw.frzVal 0 L f = g →
        ∀ s : ℝ≥0, (s : ℝ≥0∞) < L → StageLaw.frzPath 0 L f s = Sec7.shiftNN a.W t s := by
      intro g hg hgs he s hs
      rw [StageLaw.frzPath_eq (he ▸ hg), he, hgs s hs]
    by_cases htop : L = ⊤
    · refine hval _ hsh (fun _ _ => rfl) (funext fun s => ?_)
      have hs : (s : ℝ≥0∞) < L := by rw [htop]; exact ENNReal.coe_lt_top
      rw [StageLaw.frzVal, if_neg hL0, if_pos hs, hfs s hs]
    · set l := L.toNNReal with hl
      have hLl : L = (l : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      have hl0 : 0 < l := ENNReal.toNNReal_pos hL0 htop
      refine hval (fun s => Sec7.shiftNN a.W t (min s l))
        (hsh.comp (continuous_id.min continuous_const)) (fun s hs => ?_) (funext fun s => ?_)
      · rw [hLl] at hs
        show Sec7.shiftNN a.W t (min s l) = _
        rw [min_eq_left (le_of_lt (ENNReal.coe_lt_coe.1 hs))]
      · rw [StageLaw.frzVal, if_neg hL0]
        split_ifs with hs
        · rw [hfs s hs, min_eq_left]
          rw [hLl] at hs
          exact le_of_lt (ENNReal.coe_lt_coe.1 hs)
        · have hls : l ≤ s := by
            rw [hLl] at hs
            exact_mod_cast not_lt.1 hs
          rw [min_eq_right hls]
          have hdB := StageLaw.tendsto_dB hl0
          have h1 : Tendsto (fun n => Sec7.shiftNN a.W t (StageLaw.dB n l)) atTop
              (𝓝 (Sec7.shiftNN a.W t l)) :=
            (hsh.tendsto l).comp (hdB.mono_right nhdsWithin_le_nhds)
          refine (h1.congr fun n => ?_).limUnder_eq
          refine (hfs _ ?_).symm
          rw [hLl]
          exact ENNReal.coe_lt_coe.2 (StageLaw.dB_lt hl0 n)
  refine ⟨hx1, fun s hs => ?_⟩
  show (if (s : ℝ≥0∞) < x.1 then StageLaw.frzPath 0 x.1 f s else 0) = _
  rw [hx1, if_pos hs, hfrz s hs]

/-- **The restarted stage.** The stage read off the restarted drive is generated, lives for the
remaining lifetime, and the unzipping map carries its trace onto the rest of the original one. -/
theorem restart_stage (w : Word) (t : ℝ≥0) {a : Stage} (hg : a.generated) (ha : a ∈ ContStage)
    (hW0 : a.W 0 = 0) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    (N61_1.mkStage (N2_1.Ψ w (cSh w (fun _ => t) a))).generated ∧
      (N61_1.mkStage (N2_1.Ψ w (cSh w (fun _ => t) a))).life = a.life - t ∧
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life - t →
        extendFrom QuantumZipper.H (a.unzip t)
          ((N61_1.mkStage (N2_1.Ψ w (cSh w (fun _ => t) a))).η s) = a.η (t + s) := by
  obtain ⟨hlife, hdrive⟩ := drive_restart w t ha ht
  set d := N2_1.Ψ w (cSh w (fun _ => t) a) with hd
  obtain ⟨η', hgen, hcont, him, hfr, hpole, hun⟩ := restart_trace hg ha.1 hW0 ht0 ht
  set L : ℝ≥0∞ := a.life - t with hL
  have hshc : Continuous (Sec7.shiftNN a.W t) :=
    (ha.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have htr : InteractingSLE.LP.drivingTrace (d.life, d.W) = (L, η') := by
    rw [hlife, InteractingSLE.LP.drivingTrace_eq hgen hshc.continuousOn
      (Sec7.shiftNN_zero a.W t) hdrive]
    refine Prod.ext rfl (funext fun s => ?_)
    show η' (min (s : ℝ≥0∞) L).toNNReal = η' s
    rcases lt_or_ge (s : ℝ≥0∞) L with h | h
    · rw [min_eq_left h.le, ENNReal.toNNReal_coe]
    · rw [min_eq_right h, ← hfr s h]
  have hη : (N61_1.mkStage d).η = η' := by
    show StageLaw.ctrace d = η'
    unfold StageLaw.ctrace
    rw [htr]
    exact StageLaw.creg_eq hcont
  have hlife' : (N61_1.mkStage d).life = L := hlife
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hlife', fun s hs => ?_⟩
  · rw [hη, hlife']
    exact Sec7.IsGeneratingTrace.congr_lt hgen fun s hs => hdrive s hs
  · intro s _
    rw [hη]; exact him s
  · intro s hs
    rw [hlife'] at hs ⊢
    rw [hη]; exact hfr s hs
  · intro htop
    rw [hlife'] at htop
    rw [hη]; exact hpole htop
  · rw [hη]; exact (hun s hs).2

end IGBlueprint.Lib.N10_7
