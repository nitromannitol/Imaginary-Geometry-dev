import IGBlueprint.Lib.N63_1FinUme
import IGBlueprint.Lib.N50_2FinRes

/-!
# Node 63.1: the closing field of a clean host has the law of its word

`cut_sw`: the cut of a clean host is the swallowing time of its label. `law_ae`: at the swallowing time of each point, a property of almost every
field. `hostStep`: the step `HostStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis Fit fld trv)

/-- **The cut of a clean host is the swallowing time of its label.** -/
theorem _root_.IGBlueprint.Lib.N63_1Fin.cut_sw {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {Q : ℝ → ℝ} {θ : unitInterval → ℝ}
    (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (B : Blo d Q θ) (G : Stg d.K d.v) (V : ∃ A₀, Rv A₀ (pairedFill d.K d.v))
    (hf : (pairedFill d.K d.v).fillsBefore half pole) (h2K : 2 < d.k) :
    d.qV ∈ H ∧ ∃ T₀ : ℝ≥0, swE d.qV (criticalStage d.K d.v) = T₀ ∧ (criticalStage d.K d.v).η T₀ ≠ d.qV ∧
      word d = (criticalStage d.K d.v).reword (criticalPair d.K) T₀ ∧ field d = (criticalStage d.K d.v).active d.K d.v T₀ := by
  obtain ⟨s, C⟩ := cfg_of M hc S B
  obtain ⟨r₁, T⟩ := tip_of B C
  have DC : d.c.onDisks d.k (d.b.walls d.i) d.z .right := by
    have := M.geo.many h2K a .right
    rw [M.wz, M.z] at this; exact this
  have hcpt : IsCompact (closure (points d.C.dom)) := (DC.2.2 _ hc.2.1).1
  obtain ⟨g, N⟩ : ∃ g, Lnk (d.C.traversalOf d.z (d.c.side d.z .right)) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  obtain ⟨ha, -⟩ := tip_a B C T N
  have hne := tip_ne N hcpt
  obtain ⟨A₀, V⟩ := V
  have hqV : d.qV ∈ H := by
    obtain ⟨g1, g2⟩ := chart_mem S.walls.1.1 (show d.z ∈ points (d.V.window d.u) by
      rw [N34_5FinPrj.points_window]; exact ⟨d.z - d.u, S.z_mem, sub_add_cancel _ _⟩)
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  obtain ⟨t1, t2⟩ := V.time hqV
  obtain ⟨T₀, F, e1, e2⟩ := ident G.good G.path B.cho.prj V.pole hf hqV t1 t2 S.bdd
  have hA : d.inV (pt ((stage d).η T₀)) = d.a := by
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = d.a
    rw [← e2, ← C.eq, T.run, C.img, ha]
  have hη : (criticalStage d.K d.v).η T₀ ≠ d.qV := fun h => by
    refine hne ?_
    rw [← hA]
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = _
    rw [h, C.lab]
  obtain ⟨BB, hp⟩ := G.sle
  have et : d.τ = T₀ := F.cap
  have ed : driver d = (criticalStage d.K d.v).W T₀ := by unfold driver; rw [et]; rfl
  refine ⟨hqV, T₀, e1, hη, ?_, ?_⟩
  · rw [F.word hp]; unfold word depth; rw [ed]; rfl
  · rw [← F.field d.K d.v]; unfold field; rw [ed]; rfl

end IGBlueprint.Lib.N50_2Fin

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst swE)

/-- The two depths of a word. -/
def dps (w : Word) : Side → ℝ
  | .left => (w.left.getD 0 (0, 0)).1
  | .right => (w.right.getD 0 (0, 0)).1

/-- The words of the closing chords. -/
def Shp (K : ℝ) : Set Word := {w | (w.left.getD 0 (0, 0)).2 = crit K ∧ (w.right.getD 0 (0, 0)).2 = crit K ∧ Dep (dps w)}

theorem meas_left : Measurable fun w : Word => w.left.getD 0 (0, 0) := by
  simp_rw [List.getD_eq_getElem?_getD]
  exact (N2_3KK.measurable_option_getD _).comp (N2_3KK.measurable_left_get 0)

theorem meas_right : Measurable fun w : Word => w.right.getD 0 (0, 0) := by
  simp_rw [List.getD_eq_getElem?_getD]
  exact (N2_3KK.measurable_option_getD _).comp (N2_3KK.measurable_right_get 0)

theorem meas_dps : Measurable dps := measurable_pi_iff.2 fun s => by
  cases s
  · exact measurable_fst.comp meas_left
  · exact measurable_fst.comp meas_right

theorem meas_dep : MeasurableSet {e : Side → ℝ | Dep e} := by
  have h1 : Measurable fun e : Side → ℝ => e .left := measurable_pi_apply _
  have h2 : Measurable fun e : Side → ℝ => e .right := measurable_pi_apply _
  have e : {e : Side → ℝ | Dep e} = {e | e .left ≤ 0} ∩ ({e | 0 ≤ e .right} ∩ {e | e .left < e .right}) := by
    ext e; exact ⟨fun h => ⟨h.left, h.right, h.lt⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact (measurableSet_le h1 measurable_const).inter ((measurableSet_le measurable_const h2).inter (measurableSet_lt h1 h2))

theorem meas_shp (K : ℝ) : MeasurableSet (Shp K) :=
  (measurable_snd.comp meas_left (measurableSet_singleton _)).inter
    ((measurable_snd.comp meas_right (measurableSet_singleton _)).inter (meas_dps meas_dep))

/-- A word of this shape is the word of its depths. -/
theorem shp_eq {K : ℝ} {u : Word} (h : u ∈ Shp K) (hl : u.left.length = 1) (hr : u.right.length = 1) : u = wd K (dps u) := by
  obtain ⟨l, r⟩ := u
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hr
  obtain ⟨h1, h2, -⟩ := h
  have h1' : a.2 = crit K := h1
  have h2' : b.2 = crit K := h2
  show (⟨[a], [b]⟩ : Word) = ⟨[(a.1, crit K)], [(b.1, crit K)]⟩
  exact congrArg₂ (fun x y : ℝ => (⟨[(a.1, x)], [(b.1, y)]⟩ : Word)) h1' h2'

/-- **At the swallowing time of each point.** -/
theorem law_ae {K : ℝ} (hK : narrow K) {E : Set ((Side → ℝ) × HField)} (hE : UM E) (h : ∀ e, Dep e → ∀ᵐ g ∂(wd K e).field K, (e, g) ∈ E) :
    ∀ᵐ g ∂(criticalPair K).field K, ∀ y ∈ H, ∀ t : ℝ≥0, swE y (criticalStage K g) = t → (criticalStage K g).η t ≠ y →
      (criticalStage K g).reword (criticalPair K) t ∈ Shp K →
        (dps ((criticalStage K g).reword (criticalPair K) t), (criticalStage K g).active K g t) ∈ E := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := (N42_4Fin.crit_legal hK.1).1
  have h3 : ∀ᵐ p ∂coupled K (criticalPair K), ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ H → ∀ t : ℝ≥0,
      swE (TopologicalSpace.denseSeq ℂ n) p.1 = t → p.1.reword (criticalPair K) t ∈ Shp K →
        (dps (p.1.reword (criticalPair K) t), p.1.active K p.2 t) ∈ E := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ H
    · refine (ae_sw_um hK0 hw hn meas_dps (meas_shp K) hE fun u hu hl hr => ?_).mono fun p hp _ => hp
      have e := shp_eq hu hl hr
      have ho : u.ordered := e ▸ wd_ordered hu.2.2
      refine ⟨ho, ?_⟩
      have h4 := h _ hu.2.2
      rw [← e, ← N37_3.paired_snd hK0 ho] at h4
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    · exact ae_of_all _ fun p h => absurd h hn
  filter_upwards [N50_2Fin.crit_ae hK.1 h3, N50_2Fin.stg_ae hK.1] with g a3 G y hy t ht hne
  obtain ⟨ε, hε, hB⟩ := N50_2Fin.near_label G.good hy ht hne
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open isOpen_ball ⟨y, mem_ball_self hε⟩
  obtain ⟨h5, h6⟩ := hB _ hn
  exact a3 n h5 t h6

/-- **Step `HostStep`.** -/
theorem hostStep : HostStep := by
  intro I K z L R hK hR E hE hE'
  have hv := (I.h483 K hK).1
  filter_upwards [N50_2Fin.mk_ae I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, N50_2Fin.blo_ae I K z L R hK hR, N50_2Fin.resStep I K z L R hK hR,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.rv_ae I hK),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.stg_ae hK.1),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) hv,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (law_ae hK hE hE')] with h hM hS hB hr hV hG hf hl i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  obtain ⟨hq, T₀, e1, e2, e3, e4⟩ := cut_sw M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 (N48_1Fin.dual_wide hK)
  have he := depths (hr i j hc)
  have e5 : N50_2Fin.word (hst K z L R h i j) = wd K (depth (hst K z L R h i j)) := rfl
  have h1 := hl j _ S.walls S.scaled _ hq T₀ e1 e2
  have h2 : wd K (depth (hst K z L R h i j)) ∈ Shp K := ⟨rfl, rfl, by
    have : dps (wd K (depth (hst K z L R h i j))) = depth (hst K z L R h i j) := funext fun s => by cases s <;> rfl
    show Dep (dps _); rw [this]; exact he⟩
  have h3 := h1 (by rw [← e5, e3] at h2; exact h2)
  have e6 : dps (N50_2Fin.word (hst K z L R h i j)) = depth (hst K z L R h i j) := funext fun s => by cases s <;> rfl
  rw [← e6, e3, e4]
  exact h3

end IGBlueprint.Lib.N63_1Fin
