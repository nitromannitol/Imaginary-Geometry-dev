import IGBlueprint.Lib.N40_3FinPerRea
import IGBlueprint.Lib.N40_3FinRecCor

/-!
# Node 40.3: the window of a state with weights at the tip

`TipW a E v`: the marks of the word `a` at the tip are on the side `E` and have the total weight `v`. `window_exit`: for almost
every disk pair of a general word, every ray which continues `e` by the pair is seen in the window as the disk pair.
`window_one`: this window has the law of a chord with one force `v` at the root, if the other marks are off the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N28_2P3
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast)
open IGBlueprint.Lib.N27_1Fin (phys right_mark left_mark f_location)
open IGBlueprint.Lib.N29_1 (cutExteriorField)

/-- The marks at the tip are on the side `E` and have the total weight `v`. -/
structure TipW (a : CircleWord) (E : Side) (v : ℝ) : Prop where
  mark : ∀ i, a.gap i = E.select (2 * π) 0 ∨ a.gap i ∈ Ioo 0 (2 * π)
  sum : a.atGap (E.select (2 * π) 0) = v

theorem TipW.gt {a : CircleWord} {E : Side} {v : ℝ} (h : TipW a E v) (hl : a.legal) : -2 < v := by
  have hπ := Real.pi_pos
  rw [← h.sum]
  cases E with
  | left =>
    have h1 := (hl.2 (2 * π) ⟨by positivity, by unfold fullTurn; linarith⟩).2
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h2 : 2 * π ≤ a.gap i ↔ a.gap i = Side.left.select (2 * π) 0 :=
      ⟨fun h => le_antisymm (hl.1.2 i).2 h, fun h => h.ge⟩
    simp only [h2]
  | right =>
    have h1 := (hl.2 0 ⟨le_rfl, by unfold fullTurn; positivity⟩).1
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h2 : a.gap i ≤ 0 ↔ a.gap i = Side.right.select (2 * π) 0 :=
      ⟨fun h => le_antisymm h (hl.1.2 i).1, fun h => h.le⟩
    simp only [h2]

/-! ### The word of the opening -/

theorem sum_get {α : Type} (l : List α) (f : α → ℝ) : ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun n h1 h2 => by simp

theorem sum_filter_ite {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ((l.filter fun x => decide (p x)).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

open Classical in
theorem cum_side (o : Opening) (s : Side) : o.word.cum s 0 =
    ∑ i, if (s.select (o.pivot < o.a.gap i) (o.a.gap i < o.pivot) ∧ o.location i = 0) then o.a.ρ i else 0 := by
  have key : ∀ (l : List o.a.Idx) (p : o.a.Idx → Prop) [DecidablePred p],
      ∑ i : Fin ((l.filter fun x => decide (p x)).map fun i => (o.location i, o.a.ρ i)).length,
        (if |(((l.filter fun x => decide (p x)).map fun i => (o.location i, o.a.ρ i)).get i).1| ≤ 0 then
          (((l.filter fun x => decide (p x)).map fun i => (o.location i, o.a.ρ i)).get i).2 else 0) =
        (l.map fun i => if p i ∧ o.location i = 0 then o.a.ρ i else 0).sum := fun l p _ => by
    rw [sum_get _ fun x : ℝ × ℝ => if |x.1| ≤ 0 then x.2 else 0, List.map_map, sum_filter_ite]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    by_cases h1 : p i <;> by_cases h2 : o.location i = 0 <;> simp [h1, h2]
  cases s with
  | left =>
    refine (key (List.ofFn fun i : o.a.Idx => i).reverse (fun i => o.pivot < o.a.gap i)).trans ?_
    rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]; rfl
  | right =>
    refine (key (List.ofFn fun i : o.a.Idx => i) (fun i => o.a.gap i < o.pivot)).trans ?_
    rw [List.map_ofFn, List.sum_ofFn]; rfl

variable {o o' : Opening} {N : Nest} {E : Side} {v : ℝ}

/-- A mark which is not at the tip is not at the root. -/
theorem loc_off (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) {i : o.a.Idx} (hi : o.a.gap i ∈ Ioo 0 (2 * π)) :
    o.location i ≠ 0 := fun h => by
  have h1 := f_location hz hm i
  rw [h, Complex.ofReal_zero, f_zero hz] at h1
  unfold cis at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
  have h3 : o.a.v i = o.a.w + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h4 : o.a.gap i = (n + o.a.turns i : ℤ) * (2 * π) := by
    unfold CircleWord.gap CircleWord.offset; rw [h3]; push_cast; ring
  rw [h4] at hi
  have hπ := Real.pi_pos
  have h6 : (0 : ℝ) < ((n + o.a.turns i : ℤ) : ℝ) := by
    by_contra h7; nlinarith [hi.1, not_lt.1 h7]
  have h7 : ((n + o.a.turns i : ℤ) : ℝ) < 1 := by
    by_contra h7; nlinarith [hi.2, not_lt.1 h7]
  have h8 : 0 < n + o.a.turns i := by exact_mod_cast h6
  have h9 : n + o.a.turns i < 1 := by exact_mod_cast h7
  omega

/-- A mark at the tip is at the root. -/
theorem loc_tip (hz : 0 < o.z.im) {i : o.a.Idx} (hi : o.a.gap i = E.select (2 * π) 0) : o.location i = 0 := by
  refine location_root hz i ?_
  have h1 : o.a.v i = o.a.w + ((E.select 1 0 - o.a.turns i : ℤ) : ℝ) * (2 * π) := by
    have h2 : o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w = E.select (2 * π) 0 := hi
    cases E
    · have h2 : o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w = 2 * π := h2
      show _ = o.a.w + ((1 - o.a.turns i : ℤ) : ℝ) * (2 * π)
      push_cast; linarith
    · have h2 : o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w = 0 := h2
      show _ = o.a.w + ((0 - o.a.turns i : ℤ) : ℝ) * (2 * π)
      push_cast; linarith
  rw [h1]
  have h2 := N28_1Fin.cis_add_turn o.a.w (E.select 1 0 - o.a.turns i)
  rw [show o.a.w + ((E.select 1 0 - o.a.turns i : ℤ) : ℝ) * (2 * π) =
    o.a.w + 2 * π * ((E.select 1 0 - o.a.turns i : ℤ) : ℝ) by ring]
  exact h2

/-- **The word at the root** has the weight `v` on the side `E`. -/
theorem cum_tip (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (h : TipW o.a E v) (s : Side) :
    o.word.cum s 0 = (Word.one E 0 v).cum s 0 := by
  have hp := (pivot_spec o hz).1
  have h2p : o.pivot < 2 * π := hp.2
  rw [cum_side]
  by_cases hs : s = E
  · subst hs
    rw [N4_6.cum_one_self, ← h.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h.mark i with h1 | h1
    · have h3 : s.select (o.pivot < o.a.gap i) (o.a.gap i < o.pivot) := by
        cases s
        · show o.pivot < o.a.gap i; rw [h1]; exact h2p
        · show o.a.gap i < o.pivot; rw [h1]; exact hp.1
      rw [ite_eq_left ⟨h3, loc_tip hz h1⟩, ite_eq_left h1]
    · have h3 : ¬ o.a.gap i = s.select (2 * π) 0 := by
        cases s
        · exact h1.2.ne
        · exact h1.1.ne'
      rw [ite_eq_right fun h4 => loc_off hz hm h1 h4.2, ite_eq_right h3]
  · have hs' : s = E.opp := by cases s <;> cases E <;> first | rfl | exact absurd rfl hs
    rw [hs', N4_6.cum_one_opp]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun ⟨h4, h5⟩ => ?_
    rcases h.mark i with h1 | h1
    · cases E
      · have h4 : o.a.gap i < o.pivot := h4
        rw [h1] at h4; exact lt_asymm h4 h2p
      · have h4 : o.pivot < o.a.gap i := h4
        rw [h1] at h4; exact lt_asymm h4 hp.1
    · exact loc_off hz hm h1 h5

/-- **The law of the window** is that of a chord with one force. -/
theorem window_one {k : ℝ} (hk : 0 < k) (hu : o.usable N) (h : TipW o.a E v)
    (hoff : ∀ i, o.a.gap i ∈ Ioo 0 (2 * π) → o.location i ∉ N.outer.flat) :
    Equivalent (o.model.experiment N k) ((N37_3.idLaunch (.one E 0 v)).experiment N k) := by
  have hz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hm := hu.1.2.2.2.1
  have hord := word_ordered o hz hm hu.1.1.1
  have hc := cum_tip hz hm h
  have hv := h.gt hu.1.1
  have hr1 := N4_6.ready_one E hv
  have hN := hu.2.1
  have hun : unobstructed N o.word := by
    intro s x ⟨b, hb⟩ hx
    obtain ⟨i, rfl⟩ : ∃ i, x = o.location i := by
      cases s
      · obtain ⟨i, -, he⟩ := List.mem_map.1 (show (x, b) ∈ o.word.left from hb)
        exact ⟨i, (congrArg Prod.fst he).symm⟩
      · obtain ⟨i, -, he⟩ := List.mem_map.1 (show (x, b) ∈ o.word.right from hb)
        exact ⟨i, (congrArg Prod.fst he).symm⟩
    rcases h.mark i with h1 | h1
    · exact loc_tip hz h1
    · exact absurd hx (hoff i h1)
  have hr2 : o.word.ready := (N25_6Fin.window_law hk hu (surv_of_kernels hk (geo_of_valid hu.1) hu.1.1
    (RepDisk.diskKernels_diskK (b := 0) (C := 0) hk))).1
  exact ((N4_1Final.n4_1 k hk).1 N _ _ hN (N37_3.idLaunch_valid hN hr2) (N37_3.idLaunch_valid hN hr1)
    (N4_6.matches_of_flat hN k hord hr1.1 hun (N4_6.unobstructed_one N E v) hc)).1

/-- **The window of a continued ray** is the window of the disk pair. -/
theorem window_exit {p : Seed} (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hu : o.usable N) (hu' : o'.usable N) (hw : o'.a.w = o.a.w) (hz : o'.z = o.z)
    (hstr : o'.a.strength p.q = o.a.strength p.q) (hcal : o'.calibration p.q p.b p.C = 0) {e : PlaneRay} {s T : ℝ}
    (hg : e.geometricTo T) (hs : s ≤ T) {V : Window}
    (hmap : MapsTo (phys (e.trace s) o) (closure (points N.outer.inside)) (points V)) :
    ∀ᵐ y ∂L o'.a, ∀ (b : PlaneRay) (h : PlaneField), Cnt p e s y b h → Leaves V b → s ≤ b.exitTime V →
      o.fromExit N p s ((b.exitRay V, h) : ExitPair ⊤) = o'.toWindow N p.q p.b p.C y := by
  have hS : Surv (geo_of_valid hu'.1) p.q p.b p.C (L o'.a) := surv_of_kernels hp.1 _ hu'.1.1 hL
  obtain ⟨⟨t, ht, hgt, hEt, hKt, hRg⟩, -⟩ := exists_tub_ae hp.1 hu' hS
  have hinv : t.inv = o.inv := by rw [ht]; exact inv_eq' hw hz
  have hoz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hN := hu.2.1
  filter_upwards [hRg] with y hy b h hC hl hsb
  have hT : t.time y.1 = o.exitClock N y.1 := by
    unfold Tube.Tub.time Opening.exitClock
    rw [hEt, hinv]; rfl
  have hhit : pt (o.inv (y.1.tip (o.exitClock N y.1))) ∈ N.inner.edge.trace := by
    obtain ⟨-, -, hin, -⟩ := hy.exit_spec hgt
    rw [hT, hEt, hinv] at hin
    exact hin
  have htips : ∀ v ≤ o.exitClock N y.1, y.1.tip v ≠ o.poleImage ∧ o.inv (y.1.tip v) ∈ closure (points N.outer.inside) := by
    intro v hv
    obtain ⟨h3, h4⟩ := hy.tips hgt le_rfl v (hT ▸ hv)
    have hpole : t.poleImage = o.poleImage := by
      rw [ht]; unfold Opening.poleImage; rw [hw, hz]
    rw [hKt, hinv] at h4
    refine ⟨hpole ▸ h3, ?_⟩
    rw [← clos_eq_closure]
    exact clos_mono hN.2.2.2.2 (clos_mono hN.2.2.2.1 h4)
  have htr : b.trace s = e.trace s := hC.past.trace le_rfl
  have hbi : b.inv s = e.inv s := hC.past.inv le_rfl
  have hphys : (localCoord (e.inv s) ∘ o.f) = phys (e.trace s) o := funext fun z => N27_3Fin.inv_eq hg hs _
  have hb := hC.gen
  have hx : (b.exitRay V).absolute s = b.absolute s :=
    (absolute_congr ((SamePast.absolute b (b.exitTime V)).mono hsb)).symm
  have hxi : (b.exitRay V).inv s = e.inv s := by
    have h1 : (b.exitRay V).trace s = b.trace s := N27_3Fin.trace_of_past hx
    unfold PlaneRay.inv
    rw [h1, htr]
  refine Prod.ext ?_ ?_
  · show o.toEdge N ((b.exitRay V).inward s) = o'.toEdge N y.1
    rw [toEdge_eq hw hz]
    set T0 : ℝ≥0 := ⟨b.exitTime V - s, sub_nonneg.2 hsb⟩ with hT0
    have hsT : s + (T0 : ℝ) = b.exitTime V := by show s + (b.exitTime V - s) = _; ring
    have hle : o.exitClock N y.1 ≤ T0 := by
      by_contra hlt
      obtain ⟨hne, hmem⟩ := htips T0 (not_le.1 hlt).le
      have hstep := ((hb (s + T0)).2.2.2 s (by linarith [T0.coe_nonneg])).2.2.2 T0 le_rfl
      have h1 : b.inv s (pt ((b.inward s).tip T0)) = pt (b.η (s + T0)) := hstep.2.1
      have h2 := hmap hmem
      rw [← hphys] at h2
      have h3 : (localCoord (e.inv s) ∘ o.f) (o.inv (y.1.tip T0)) = b.η (s + T0) := by
        show value (e.inv s (pt (o.f (o.inv (y.1.tip T0))))) = _
        rw [f_inv hoz hne, ← hbi, hC.tip, h1]; rfl
      rw [h3, hsT] at h2
      exact hl.1 h2
    refine (toEdge_congr (T := T0) (fun v hv => ?_) hhit hle).symm
    rw [hC.tip]
    have h4 := tip_stopped (a := b) 0 (s := s) (T := b.exitTime V) (t := v) (by
      have : (v : ℝ) ≤ T0 := NNReal.coe_le_coe.2 hv
      linarith)
    have h5 : b.addIndex 0 = b := by
      show (⟨fun s => b.U s + (0 : ℤ) * fullTurn, b.X, b.η⟩ : PlaneRay) = b
      simp
    rwa [h5] at h4
  · obtain ⟨c1, c2⟩ := opening_conf hu
    have c3 := f_mid hu
    obtain ⟨d1, d2, d3⟩ := N21_2Fin.chart_conf hb s
    have hbt := N21_2Fin.contOn_chart_back hb p s
    have hct : ContinuousOn (o.windowTerm N p.q p.b) (points N.middle.inside) := cont_win hu p
    have hch : (b.exitRay V).chartTerm p s = e.chartTerm p s :=
      N21_2Fin.chartTerm_past ((N27_3Fin.trace_of_past hx).trans htr) p
    have hch' : b.chartTerm p s = e.chartTerm p s := N21_2Fin.chartTerm_past htr p
    show pullAdd N.middle.inside (localCoord ((b.exitRay V).inv s) ∘ o.f)
      (fun z => o.windowTerm N p.q p.b z - (b.exitRay V).chartTerm p s ((localCoord ((b.exitRay V).inv s) ∘ o.f) z)) h =
      pullAdd N.middle.inside o'.f (fun z => o'.windowTerm N p.q p.b z - o'.calibration p.q p.b p.C) y.2
    rw [hcal, f_eq hw hz, windowTerm_eq' hw hz _ hstr, hxi, hch]
    simp only [sub_zero]
    have e1 := (pullAdd_restr c1 c2 c3 punctured_le hct y.2).symm
    refine Eq.trans ?_ e1.symm
    rw [← hC.cut]
    unfold cutExteriorField
    rw [N4_6FieldCompose.pullAdd_comp d1 d2 (fun _ _ => mem_univ _) hbt c1 c2 c3 hct]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) fun u _ => ?_
    · show localCoord (e.inv s) (o.f u) = localCoord (b.inv s) (o.f u); rw [hbi]
    · show o.windowTerm N p.q p.b u - e.chartTerm p s (localCoord (e.inv s) (o.f u)) =
        -b.chartTerm p s (localCoord (b.inv s) (o.f u)) + _
      rw [hbi, hch']; ring

end IGBlueprint.Lib.N40_3Fin
