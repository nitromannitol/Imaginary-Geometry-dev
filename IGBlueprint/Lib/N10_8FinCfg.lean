import IGBlueprint.Lib.N10_8FinLaw
import IGBlueprint.Lib.N10_4FinChart
import IGBlueprint.S10CrossData

/-!
# Node 10.8: the configuration of a crossing setup

`slit_ends`: the chart of a slit sends `0` to the tip and the pole to the pole. `clear_ends`: a chart whose slit
avoids the bands is low at `0` and high at the pole. `cfg_of`: the crosscuts of a `CrossingSetup`, along an
increasing choice of indices, are a configuration.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N10_4Fin
open QuantumZipper (fwdHull)
open InteractingSLE (fwdHull_eq_of_eqOn fwdMapInv_eq_of_eqOn)

/-- **The ends of the chart of a slit.** -/
theorem slit_ends {a : Stage} {t : ℝ≥0} (h : SlitMap a t) :
    a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole := by
  obtain ⟨hg, ht, ht0, -⟩ := h
  obtain ⟨T, htT, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := ENNReal.coe_lt_coe.1 htT
  set b : Stage := ⟨⟨fun s => a.W (min s T), a.V, T⟩, fun s => a.η (min s T)⟩ with hb
  have hrd : ∀ r ∈ Icc (0 : ℝ) T, b.toDrive.realDriver r = a.toDrive.realDriver r := fun r hr => by
    show a.W (min r.toNNReal T) = a.W r.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hη : ∀ s ≤ T, b.η s = a.η s := fun s hs => by
    show a.η (min s T) = a.η s
    rw [min_eq_left hs]
  have hW : Continuous b.W := by
    have h1 : b.W = fun s : ℝ≥0 => a.toDrive.realDriver (((min s T : ℝ≥0)) : ℝ) := by
      funext s
      show a.W (min s T) = a.W (((min s T : ℝ≥0)) : ℝ).toNNReal
      rw [Real.toNNReal_coe]
    rw [h1]
    exact (driver_cont hg hT).comp_continuous (by fun_prop) fun s =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have hgb : b.generated := by
    refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun e => ?_⟩
    · rw [hη 0 zero_le]; exact hg.1.1
    · refine (hg.1.2.1.mono fun s (hs : (s : ℝ≥0∞) ≤ T) => hs.trans hT.le).congr fun s hs => ?_
      exact hη s (ENNReal.coe_le_coe.1 hs)
    · have hsT : s < T := ENNReal.coe_lt_coe.1 hs
      have h1 := hg.1.2.2 s ((ENNReal.coe_lt_coe.2 hsT).trans hT)
      have e1 : fwdHull (fun x : ℝ => b.W x.toNNReal) s = fwdHull (fun x : ℝ => a.W x.toNNReal) s :=
        fwdHull_eq_of_eqOn s.coe_nonneg (NNReal.coe_lt_coe.2 hsT) hrd
      have e2 : b.η '' Icc 0 s = a.η '' Icc 0 s := image_congr fun r hr => hη r (hr.2.trans hsT.le)
      rw [e1, e2]
      exact h1
    · rw [hη s (ENNReal.coe_le_coe.1 hs)]
      exact hg.2.1 s (hs.trans hT.le)
    · have h1 : T ≤ s := ENNReal.coe_le_coe.1 hs
      show a.η (min s T) = a.η (min (T : ℝ≥0∞).toNNReal T)
      rw [min_eq_right h1, ENNReal.toNNReal_coe, min_self]
    · exact absurd e ENNReal.coe_ne_top
  have hb0 : b ∈ N10_6Fin.GSt := ⟨hgb, hW, by
    show a.W (min 0 T) = 0
    rw [min_eq_left zero_le]
    exact driver_zero hg (lt_of_le_of_lt zero_le hT)⟩
  have h1 := zp_stage hb0 ht0 htT
  have e : b.zipChart t = a.zipChart t := by
    have e1 : b.unzip t = a.unzip t :=
      fwdMapInv_eq_of_eqOn t.coe_nonneg (NNReal.coe_lt_coe.2 htT') hrd
    unfold Stage.zipChart
    rw [e1]
  rw [e, hη t htT'.le] at h1
  exact ⟨h1.2.1, h1.2.2.1⟩

/-- The trace of a slit, in the closed half-plane, from `0` to the tip. -/
theorem slit_trace {a : Stage} {t : ℝ≥0} (h : SlitMap a t) :
    (a.segment t).trace ⊆ closure half ∧ pt 0 ∈ (a.segment t).trace ∧ pt (a.η t) ∈ (a.segment t).trace ∧
      IsPreconnected (a.segment t).trace := by
  obtain ⟨hg, ht, -, -⟩ := h
  refine ⟨fun p hp => ?_, (mem_seg hg).2 ⟨0, zero_le, by rw [hg.1.1]⟩, (mem_seg hg).2 ⟨t, le_rfl, rfl⟩,
    isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn⟩
  obtain ⟨s, hs, rfl⟩ := (mem_seg hg).1 hp
  exact mem_closed.2 (hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans ht.le))

/-- A connected set that avoids a band is on one side of it. -/
theorem one_side {S : Set Sph} (hS : IsPreconnected S) {h r : ℝ} (hr : 0 ≤ r) (hd : Disjoint S (band h r)) :
    ((S ∩ {z | low (h - r) z}).Nonempty → S ⊆ {z | low (h - r) z}) ∧
      ((S ∩ {z | high (h + r) z}).Nonempty → S ⊆ {z | high (h + r) z}) := by
  have h1 : Disjoint {z | low (h - r) z} {z | high (h + r) z} := disjoint_left.2 fun z hz hz' =>
    high_not_low (high_mono (by linarith) hz') hz
  have h2 : S ⊆ {z | low (h - r) z} ∪ {z | high (h + r) z} := fun z hz => by
    by_contra hn
    rw [mem_union, not_or] at hn
    exact disjoint_left.1 hd hz ⟨hn.2, hn.1⟩
  exact ⟨fun h3 => hS.subset_left_of_subset_union (N14_1.isOpen_low _) (N14_1.isOpen_high _) h1 h2 h3,
    fun h3 => hS.subset_right_of_subset_union (N14_1.isOpen_low _) (N14_1.isOpen_high _) h1 h2 h3⟩

theorem sub_ends {g : SphereMap} (h : JordanSubstrip g) : g (pt 0) = pt 0 ∧ g pole = pole := by
  obtain ⟨U, -, hs⟩ := h
  exact ⟨hs.1.2.1, hs.1.2.2⟩

/-- **A chart with a clear slit** is a chart of the half-plane that is low at `0` and high at the pole. -/
theorem clear_ends {f : SphereMap} {R : Region} (h : ClearSlit f R) :
    Zp f ∧ ∀ e r : ℝ, 0 ≤ r → band e r ⊆ R → low e (f (pt 0)) ∧ high e (f pole) := by
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  rcases h with h | ⟨g, a, t, hg, ha, h⟩
  · refine ⟨(cht_sub h).zp, fun e r _ _ => ?_⟩
    rw [(sub_ends h).1, (sub_ends h).2]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g0, g1⟩ := sub_ends hg
  obtain ⟨z0, z1⟩ := slit_ends ha
  obtain ⟨s1, s2, s3, s4⟩ := slit_trace ha
  have hgc := (cht_sub hg).cont
  rcases h with ⟨he, hd⟩ | ⟨he, hd⟩
  · refine ⟨zp_congr (zp_comp (cht_sub hg) (zp_slit ha)) he, fun e r hr hR => ⟨?_, ?_⟩⟩
    · have e0 : f (pt 0) = g (pt (a.η t)) := by
        rw [he N17_2Chart.pt_zero_mem]; show g (a.zipChart t (pt 0)) = _; rw [z0]
      rw [N6_4Fin.trace_map_on hc s1 hgc] at hd
      have h1 := (one_side (s4.image g (hgc.mono s1)) hr (hd.mono_right hR)).1
        ⟨g (pt 0), ⟨_, s2, rfl⟩, by rw [g0]; exact Or.inl rfl⟩
      rw [e0]
      exact low_mono (by linarith) (h1 ⟨_, s3, rfl⟩)
    · rw [he N17_2Chart.pole_mem]; show high e (g (a.zipChart t pole)); rw [z1, g1]; exact Or.inl rfl
  · refine ⟨zp_congr (zp_comp (cht_sub hg) (zp_zp N9_3Fin.cht_exchange.zp
      (zp_zp (zp_slit ha) N9_3Fin.cht_exchange.zp))) he, fun e r hr hR => ⟨?_, ?_⟩⟩
    · rw [he N17_2Chart.pt_zero_mem]
      show low e (g (exchange (a.zipChart t (exchange (pt 0)))))
      rw [N7_1C.exchange_zero, z1, N7_1C.exchange_pole, g0]; exact Or.inl rfl
    · have e0 : f pole = (g ∘ exchange) (pt (a.η t)) := by
        rw [he N17_2Chart.pole_mem]
        show g (exchange (a.zipChart t (exchange pole))) = _
        rw [N7_1C.exchange_pole, z0]; rfl
      have hgc' : ContinuousOn (g ∘ exchange) (closure half) :=
        hgc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
      rw [N6_4Fin.trace_map_on hc s1 hgc'] at hd
      have h1 := (one_side (s4.image _ (hgc'.mono s1)) hr (hd.mono_right hR)).2
        ⟨(g ∘ exchange) (pt 0), ⟨_, s2, rfl⟩, by
          show high _ (g (exchange (pt 0))); rw [N7_1C.exchange_zero, g1]; exact Or.inl rfl⟩
      rw [e0]
      exact high_mono (by linarith) (h1 ⟨_, s3, rfl⟩)

/-- A valid level cut is a crosscut path. -/
theorem wc_of {C : LevelCut} {f : SphereMap} (h : C.valid f) : Wc C.arc.run C.radius := by
  obtain ⟨⟨h1, h2, -, -⟩, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, -⟩ := h
  have hx' : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
  have hy' : 0 < y := by have : 0 < Side.right.sign * y := hy; simpa only [Side.sign, one_mul] using this
  have r1 : C.radius .left = -x := by
    show ‖value C.arc.start‖ = -x
    rw [← ex]; show ‖((x : ℝ) : ℂ)‖ = -x
    rw [Complex.norm_real, Real.norm_of_nonpos hx'.le]
  have r2 : C.radius .right = y := by
    show ‖value C.arc.finish‖ = y
    rw [← ey]; show ‖((y : ℝ) : ℂ)‖ = y
    rw [Complex.norm_real, Real.norm_of_nonneg hy'.le]
  refine ⟨N1_2.continuousOn_run _, h1, ?_, ?_, ?_, fun t ht => h2 ⟨t, ht, rfl⟩⟩
  · rintro (_ | _)
    · rw [r1]; linarith
    · rw [r2]; exact hy'
  · rw [r1, neg_neg]; exact ex.symm
  · rw [r2]; exact ey.symm

/-- The crosscuts along a choice of indices, as a sequence. -/
def seq {n m : ℕ} (V : Fin n → LevelCut) (e : Fin m → Fin n) (i : ℕ) : LevelCut :=
  if hi : i < m then V (e ⟨i, hi⟩) else ⟨0, default⟩

theorem seq_eq {n m : ℕ} (V : Fin n → LevelCut) (e : Fin m → Fin n) (i : Fin m) : seq V e i = V (e i) := by
  unfold seq; rw [dite_eq_left i.2]

/-- **The configuration of a crossing setup.** -/
theorem cfg_of {f : SphereMap} {n m : ℕ} {V : Fin n → LevelCut} {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hS : CrossingSetup f V b D) {e : Fin m → Fin n} (he : StrictMono e) :
    Cfg f m (fun i => (seq V e i).arc.run) (fun i => (seq V e i).radius) (fun i => (seq V e i).h) D := by
  obtain ⟨hc, hv, hi⟩ := hS
  obtain ⟨h1, h2⟩ := clear_ends hc
  have hs : ∀ i (hi : i < m), seq V e i = V (e ⟨i, hi⟩) := fun i hi => seq_eq V e ⟨i, hi⟩
  have hband : ∀ j, band (V j).h (b + D) ⊆ ⋃ i, band (V i).h (b + D) := fun j =>
    subset_iUnion (fun i => band (V i).h (b + D)) j
  refine ⟨h1, fun i hi => ?_, fun i hi p hp => ?_, fun i j hij hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hs i hi]; exact wc_of (hv _)
  · rw [hs i hi] at hp ⊢; exact (hv _).2.2.2 ⟨p, hp, rfl⟩
  · simp only [hs i (hij.trans hj), hs j hj]
    exact (hi _ _ (he (show (⟨i, hij.trans hj⟩ : Fin m) < ⟨j, hj⟩ from hij))).1
  · simp only [hs i hi]; exact (h2 _ _ (add_nonneg hb hD) (hband _)).2
  · simp only [hs i hi]; exact (h2 _ _ (add_nonneg hb hD) (hband _)).1

end IGBlueprint.Lib.N10_8Fin
