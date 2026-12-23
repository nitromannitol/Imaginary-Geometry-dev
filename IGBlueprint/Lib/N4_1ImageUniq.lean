import IGBlueprint.Lib.N4_1ImageBpath
import IGBlueprint.Lib.N4_1ImageStop
import IGBlueprint.Lib.N4_1AdaptStop
import IGBlueprint.Lib.N6_1Thru

/-!
# Node 4.1, the law of the image: one sample of the continued evolution

`Pick` collects one sample `z` of an evolution of the word of `B` which runs with the image stage
`b` up to some inner time. Then `z` runs with `b` up to the end `s S`:

* `Pick.agree`: drivers and marks, `Pick.life`: `s S ≤ z.life`, `Pick.eta`: traces;
* `Pick.chart`: the image chart for `z`;
* `Pick.stopAt`: `s S` is the first time of the edge for `z`, or its lifetime.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- One sample of the continued evolution. -/
structure Pick (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0)
    (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (β : ℝ≥0 → ℝ) (z : Stage) (γ : ℝ≥0 → ℝ) (T₀ : ℝ≥0) :
    Prop where
  smp : Smp q N A B l r K a b S s f β
  S0 : 0 < S
  bg : b.generated
  bl : b.life = (s S : ℝ≥0∞)
  eq : ∀ u ≤ s S, √q * γ u = b.toDrive.realDriver u -
    ∫ v in (0 : ℝ)..u, wdrift B.word b.toDrive.realDriver v
  zg : z.generated
  zW : Continuous z.W
  zη : Continuous z.η
  pz : IsIntegratedSLEPath q B.word.xL B.word.xR B.word.ρL B.word.ρR z.W (z.toDrive.left B.word)
    (z.toDrive.right B.word) γ z.life
  T0 : 0 < T₀
  Tl : T₀ < s S
  ag : ∀ t < T₀, (t : ℝ≥0∞) < z.life → z.W t = b.W t ∧
    (∀ i, z.toDrive.left B.word i t = imgL B.word b.toDrive.realDriver i t) ∧
    ∀ j, z.toDrive.right B.word j t = imgR B.word b.toDrive.realDriver j t

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ} {z : Stage} {γ : ℝ≥0 → ℝ} {T₀ : ℝ≥0}

variable (H : Pick q N A B l r K a b S s f β z γ T₀)
include H

theorem Pick.pz_upTo : IsSLEPathUpTo q B.word.xL B.word.xR B.word.ρL B.word.ρR z.W
    (z.toDrive.left B.word) (z.toDrive.right B.word) γ z.life := H.pz.isSLEPathUpTo le_rfl

theorem Pick.pb : IsSLEPathUpTo q B.word.xL B.word.xR B.word.ρL B.word.ρR b.W
    (imgL B.word b.toDrive.realDriver) (imgR B.word b.toDrive.realDriver) γ (s S) :=
  H.smp.pathB H.S0 H.eq

theorem Pick.hW : Continuous b.W := H.smp.two.setup.cW

/-- The state at a time before the lifetime of `z`, after agreement before it. -/
theorem Pick.agree_at {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < z.life)
    (hag : ∀ t < T, z.W t = b.W t ∧
      (∀ i, z.toDrive.left B.word i t = imgL B.word b.toDrive.realDriver i t) ∧
      ∀ j, z.toDrive.right B.word j t = imgR B.word b.toDrive.realDriver j t) :
    z.W T = b.W T ∧ (∀ i, z.toDrive.left B.word i T = imgL B.word b.toDrive.realDriver i T) ∧
      ∀ j, z.toDrive.right B.word j T = imgR B.word b.toDrive.realDriver j T := by
  have hsub : Iic T ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < z.life} := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast (show t ≤ T from ht)) hT
  have hgc : Continuous b.toDrive.realDriver := H.smp.two.wb
  refine ⟨Assembly.eq_of_eqOn_Iio hT0 H.zW.continuousOn H.hW.continuousOn
    fun t ht => (hag t ht).1, fun i => ?_, fun j => ?_⟩
  · exact Assembly.eq_of_eqOn_Iio hT0 ((H.pz_upTo.continuousOn_vL i).mono hsub)
      (continuous_imgL hgc B.word i).continuousOn fun t ht => (hag t ht).2.1 i
  · exact Assembly.eq_of_eqOn_Iio hT0 ((H.pz_upTo.continuousOn_vR j).mono hsub)
      (continuous_imgR hgc B.word j).continuousOn fun t ht => (hag t ht).2.2 j

/-- **Agreement before the end and the lifetime.** -/
theorem Pick.agree {t : ℝ≥0} (hts : t < s S) (htz : (t : ℝ≥0∞) < z.life) : z.W t = b.W t ∧
    (∀ i, z.toDrive.left B.word i t = imgL B.word b.toDrive.realDriver i t) ∧
      ∀ j, z.toDrive.right B.word j t = imgR B.word b.toDrive.realDriver j t := by
  rcases lt_or_ge t T₀ with htT | hTt
  · exact H.ag t htT htz
  have hTz : (T₀ : ℝ≥0∞) < z.life := lt_of_le_of_lt (by exact_mod_cast hTt) htz
  obtain ⟨e0, eL, eR⟩ := H.agree_at H.T0 hTz fun s hs =>
    H.ag s hs (lt_trans (by exact_mod_cast hs) hTz)
  have hts' : (t : ℝ≥0∞) < (s S : ℝ≥0∞) := by exact_mod_cast hts
  have s1 := H.pb.shift (show (T₀ : ℝ≥0∞) < (s S : ℝ≥0∞) by exact_mod_cast H.Tl)
  have s2 := H.pz_upTo.shift hTz
  have e1 : (fun i => z.toDrive.left B.word i T₀ - z.W T₀) =
      fun i => imgL B.word b.toDrive.realDriver i T₀ - b.W T₀ := funext fun i => by rw [eL i, e0]
  have e2 : (fun j => z.toDrive.right B.word j T₀ - z.W T₀) =
      fun j => imgR B.word b.toDrive.realDriver j T₀ - b.W T₀ := funext fun j => by rw [eR j, e0]
  rw [e1, e2] at s2
  have hsep : ∀ i j, imgL B.word b.toDrive.realDriver i T₀ - b.W T₀ <
      imgR B.word b.toDrive.realDriver j T₀ - b.W T₀ := by
    intro i j
    have := imgL_lt_imgR H.smp.two.wb H.smp.two.hB.1.1 H.T0 i j
    linarith
  have hlt : ((t - T₀ : ℝ≥0) : ℝ≥0∞) < min ((s S : ℝ≥0∞) - T₀) (z.life - T₀) := by
    rw [lt_min_iff, Assembly2.coe_lt_sub_iff, Assembly2.coe_lt_sub_iff, add_tsub_cancel_of_le hTt]
    exact ⟨hts', htz⟩
  obtain ⟨hA0, hAL, hAR⟩ := UpTo.agree_of_lt_min hsep s1 s1.driverEq s2 s2.driverEq hlt
  simp only [Assembly2.shiftAt, add_tsub_cancel_of_le hTt] at hA0 hAL hAR
  refine ⟨by linarith, fun i => ?_, fun j => ?_⟩
  · have := hAL i
    linarith
  · have := hAR j
    linarith

theorem Pick.life_pos : 0 < z.life := by
  rcases eq_or_ne z.life 0 with h0 | h0
  · exact absurd (H.pz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) H.smp.two.hB.1.2
  · exact pos_iff_ne_zero.2 h0

/-- **The continued evolution lives up to the end.** -/
theorem Pick.life : (s S : ℝ≥0∞) ≤ z.life := by
  by_contra hlt
  push Not at hlt
  have hfin : z.life ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  set L := z.life.toNNReal with hL
  have hLe : (L : ℝ≥0∞) = z.life := ENNReal.coe_toNNReal hfin
  have hL0 : 0 < L := by
    have := H.life_pos
    rw [← hLe] at this
    exact_mod_cast this
  have hLs : L < s S := by rw [← hLe] at hlt; exact_mod_cast hlt
  have hgc : Continuous b.toDrive.realDriver := H.smp.two.wb
  have hF : Continuous fun t : ℝ≥0 => (b.W t, fun i => imgL B.word b.toDrive.realDriver i t,
      fun j => imgR B.word b.toDrive.realDriver j t) :=
    H.hW.prodMk ((continuous_pi fun i => continuous_imgL hgc B.word i).prodMk
      (continuous_pi fun j => continuous_imgR hgc B.word j))
  have hthr := H.pz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 L hL0 hLe (b.W L)
    (fun i => imgL B.word b.toDrive.realDriver i L)
    (fun j => imgR B.word b.toDrive.realDriver j L) (by
      refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < L := ht
      obtain ⟨h1, h2, h3⟩ := H.agree (ht'.trans hLs) (by rw [← hLe]; exact_mod_cast ht')
      exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun j => (h3 j).symm)))
  refine H.smp.not_thrB H.S0 hLs ?_
  rw [N6_1.realDriver_coe]
  exact hthr

theorem Pick.driver {u : ℝ≥0} (hu : u ≤ s S) : z.W u = b.W u := by
  have h : ∀ v < s S, z.W v = b.W v := fun v hv =>
    (H.agree hv (lt_of_lt_of_le (by exact_mod_cast hv) H.life)).1
  rcases hu.lt_or_eq with h1 | h1
  · exact h u h1
  · rw [h1]
    exact Assembly.eq_of_eqOn_Iio (lt_trans H.T0 H.Tl) H.zW.continuousOn H.hW.continuousOn h

/-- **The traces agree up to the end.** -/
theorem Pick.eta {u : ℝ≥0} (hu : u ≤ s S) : z.η u = b.η u := by
  have h : ∀ v < s S, z.η v = b.η v := fun v hv => by
    have h1 : (v : ℝ≥0∞) < b.life := by rw [H.bl]; exact_mod_cast hv
    have h2 : (v : ℝ≥0∞) < z.life := lt_of_lt_of_le (by exact_mod_cast hv) H.life
    rw [← LP.traceAt_eq_of_isGeneratingTrace H.zg.1 H.zW.continuousOn H.pz.1 h2,
      ← LP.traceAt_eq_of_isGeneratingTrace H.bg.1 H.hW.continuousOn H.smp.two.setup.W0 h1]
    exact LP.traceAt_congr fun u hu => H.driver (hu.trans hv.le)
  rcases hu.lt_or_eq with h1 | h1
  · exact h u h1
  · rw [h1]
    have hs0 : 0 < s S := lt_trans H.T0 H.Tl
    have hbc : ContinuousOn b.η (Iic (s S)) := H.bg.1.2.1.mono fun t ht => by
      rw [mem_ofPred_eq, H.bl]; exact_mod_cast (show t ≤ s S from ht)
    refine EqOn.of_subset_closure (s := Iio (s S)) (fun v hv => h v hv) H.zη.continuousOn hbc
      Iio_subset_Iic_self ?_ (mem_Iic.2 le_rfl)
    rw [closure_Iio' (show (Iio (s S)).Nonempty from ⟨0, hs0⟩)]

/-- **The image chart for the continued evolution.** -/
theorem Pick.chart : ImageChart N A B l r K a z S s f := by
  have h := H.smp.two.chart
  have hs : ∀ t ≤ S, s t ≤ s S := fun t ht => H.smp.clock_mono ht
  have hW : ∀ u ≤ s S, z.W u = b.W u := fun u hu => H.driver hu
  have hh : ∀ t ≤ S, z.toDrive.hull (s t) = b.toDrive.hull (s t) := fun t ht =>
    N4_1Adapt.hull_congr H.zW H.hW fun u hu => hW u (hu.trans (hs t ht))
  have hf : ∀ t ≤ S, ∀ y, flow z (s t) y = flow b (s t) y := fun t ht y => by
    unfold flow
    rw [N4_1Adapt.centered_congr (fun u hu => hW u (hu.trans (hs t ht))) y, hW _ (hs t ht)]
  exact
    { life := h.life
      life' := H.life
      zero := h.zero
      mono := h.mono
      cont := h.cont
      trace := fun t ht => by rw [H.eta (hs t ht)]; exact h.trace t ht
      hull := fun t ht z hz => by rw [hh t ht]; exact h.hull t ht z hz
      hull_sub := h.hull_sub
      hull_sub' := fun t ht => by rw [hh t ht]; exact h.hull_sub' t ht
      chart := fun t ht z hz hzh => by rw [hf t ht]; exact h.chart t ht z hz hzh
      ends := fun x hx => by
        obtain ⟨h1, ⟨u, hu⟩, h3⟩ := h.ends x hx
        refine ⟨h1, ⟨u, ?_⟩, fun t ht => by rw [hf t ht]; exact h3 t ht⟩
        exact (InteractingSLE.Ito.isForwardSol_iff_of_eqOn (N4_1Adapt.eqOn_rd hW) u).2 hu
      near := h.near
      driver := fun t ht => by rw [hW _ (hs t ht)]; exact h.driver t ht
      clock := h.clock
      bound := h.bound
      gap := h.gap
      size := h.size }

/-- The two traces are on the edge at the same times. -/
theorem Pick.edge {t : ℝ≥0} (ht : t ≤ S) : pt (z.η (s t)) ∈ B.embed '' N.inner.edge.trace ↔
    pt (a.η t) ∈ A.embed '' N.inner.edge.trace := by
  obtain ⟨p, hp, h1, h2⟩ := H.smp.two.chart.trace t ht
  have hin : closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) :=
    closure_inner_subset H.smp.two.hN
  have hed : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) :=
    edge_subset H.smp.two.hN
  rw [H.eta (H.smp.clock_mono ht), h1, h2]
  constructor
  · rintro ⟨e, he, hee⟩
    rw [← H.smp.two.hB.2.2.2.1 (hed he) (hin hp) hee]
    exact mem_image_of_mem _ he
  · rintro ⟨e, he, hee⟩
    rw [← H.smp.two.hA.2.2.2.1 (hed he) (hin hp) hee]
    exact mem_image_of_mem _ he

/-- **The end is the exit or death of the continued evolution.** -/
theorem Pick.stopAt (hst : StopAt N A a S) : StopAt N B z (s S) := by
  refine ⟨H.life, fun u hu => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := H.smp.onto hu.le
    rw [H.edge ht]
    exact hst.before t (lt_of_le_of_ne ht fun h => by rw [h] at hu; exact lt_irrefl _ hu)
  · rcases hst.last with h | h
    · exact Or.inl ((H.edge le_rfl).2 h)
    · refine Or.inr (le_antisymm H.life ?_)
      by_contra hlt
      push Not at hlt
      have HS := H.smp
      have hga := HS.geoA H.S0
      have hgc : Continuous a.toDrive.realDriver := HS.two.wa
      have hF : Continuous fun t : ℝ≥0 => (a.W t, fun i => imgL A.word a.toDrive.realDriver i t,
          fun j => imgR A.word a.toDrive.realDriver j t) :=
        HS.two.setup.cw.prodMk ((continuous_pi fun i => continuous_imgL hgc A.word i).prodMk
          (continuous_pi fun j => continuous_imgR hgc A.word j))
      have hpa := HS.path.isSLEPathUpTo le_rfl
      have hthr := HS.path.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S H.S0 h (a.W S)
        (fun i => imgL A.word a.toDrive.realDriver i S)
        (fun j => imgR A.word a.toDrive.realDriver j S) (by
          refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : (t : ℝ≥0∞) < a.life := by
            rw [← h]; exact_mod_cast (show t < S from ht)
          exact Prod.ext rfl (Prod.ext (funext fun i => (path_imgL hpa HS.two.setup.cw ht' i).symm)
            (funext fun j => (path_imgR hpa HS.two.setup.cw ht' j).symm)))
      have hB := (HS.thr_iff le_rfl).2 (by rw [N6_1.realDriver_coe]; exact hthr)
      obtain ⟨e0, eL, eR⟩ := H.agree_at (lt_trans H.T0 H.Tl) hlt fun t ht =>
        H.agree ht (lt_trans (by exact_mod_cast ht) hlt)
      refine H.pz_upTo.not_threshold hlt ?_
      rw [e0, show (fun i => z.toDrive.left B.word i (s S)) = fun i =>
        imgL B.word b.toDrive.realDriver i (s S) from funext eL,
        show (fun j => z.toDrive.right B.word j (s S)) = fun j =>
        imgR B.word b.toDrive.realDriver j (s S) from funext eR, ← N6_1.realDriver_coe]
      exact hB

end IGBlueprint.Lib.N4_1Image
