import IGBlueprint.Lib.N6_3Past

/-!
# Node 6.3: the terminal bridge through a restart at a fixed time

IG.tex 2353-2356: "conditional on one initial stub the slit word is legal with the same final
cumulatives and unchanged domain near the target". The stub of level `N` is read off the driver
on `[0, rad N ^ 2]` (`N6_3Zero.G`), so we restart at the fixed time `t = rad N ^ 2` and use the
Markov property of `N6_3Past` jointly with the whole past.

* `pastσ`, `past_le`, `markov_past`: the restart identity for sets measurable for the product of
  the past σ-algebra at `t` and the Borel sets of curves.
* `kpath`, `measurable_kpath_past`, `pstub`, `measurable_pstub_past`, `pstub_eq`: the initial stub
  is a past function at any `t ≥ rad N ^ 2`.
* `hterm_of_restart`: the terminal bridge `hterm` of `n6_3_of_term` at level `N` from
  - `hlife`: the lifetime is infinite almost surely;
  - a terminal reading `Θ a` of the restarted path, measurable jointly with the past (`hΘ`),
    giving the reversed chord's terminal germ (`hpath`);
  - the terminal identification of the read restarted path (`hker`).
* `hker_of_ident`: `hker` from `TermIdent` of the restarted word (legal, `total_reword`) and a
  chart keeping the target.
* `n6_3_of_restart`: the node.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N2_1 InteractingSLE.LawUnique

/-! ### The past σ-algebra -/

/-- The killed driving σ-algebra of a stage up to time `t`. -/
abbrev pastσ (w : Word) (t : ℝ≥0) : MeasurableSpace Stage :=
  InteractingSLE.killedDrivingSigma (fun s (a : Stage) => a.W s)
    (fun i s (a : Stage) => a.toDrive.left w i s) (fun j s (a : Stage) => a.toDrive.right w j s)
    (fun a : Stage => a.life) t

theorem past_le (w : Word) (t : ℝ≥0) : pastσ w t ≤ (inferInstance : MeasurableSpace Stage) := by
  intro B hB
  have hlife := PathMeasurable.measurable_life
  have hWa := N2_1.adapted_const (X := fun s (a : Stage) => a.W s) hlife fun s => stW s
  have hLa : ∀ i : Fin w.left.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.left w i s) :=
    fun i => N2_1.adapted_const hlife fun s => stV .left i.val s
  have hRa : ∀ j : Fin w.right.length, InteractingSLE.AdaptedBefore _ (fun a : Stage => a.life)
      (fun s (a : Stage) => a.toDrive.right w j s) :=
    fun j => N2_1.adapted_const hlife fun s => stV .right j.val s
  exact measurableSet_of_past (X := id) hWa hLa hRa (B := B) hB

/-- **The restart identity jointly with the whole past.** -/
theorem markov_past {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {D : Set (Stage × Curve)} (hD : MeasurableSet[(pastσ w t).prod inferInstance] D) :
    stageLaw K w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} =
      ∫⁻ a in {a | (t : ℝ≥0∞) < a.life}, rker hK w t a (Prod.mk a ⁻¹' D) ∂stageLaw K w :=
  markov_joint (mX := pastσ w t) hK hw ht (Φ := id) (fun _ hS => hS)
    (fun S hS => past_le w t S hS) hD

/-! ### The initial stub is a past function -/

/-- The driver killed at the lifetime. -/
def kpath (a : Stage) : ℝ≥0 → ℝ := fun s => if (s : ℝ≥0∞) < a.life then a.W s else 0

theorem measurable_kpath_past (w : Word) (t : ℝ≥0) :
    Measurable[pastσ w t, InteractingSLE.LP.ZeroOne.pathPast t] kpath := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap kpath (⨆ s : {s : ℝ≥0 // s ≤ t},
    MeasurableSpace.comap (fun x : ℝ≥0 → ℝ => x s.1) inferInstance) ≤ _
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  rintro ⟨s, hs⟩
  rw [← measurable_iff_comap_le]
  intro A hA
  have e : (fun x : ℝ≥0 → ℝ => x s) ∘ kpath ⁻¹' A =
      {a : Stage | (s : ℝ≥0∞) < a.life ∧ (a.W s, fun i => a.toDrive.left w i s,
          fun j => a.toDrive.right w j s) ∈ A ×ˢ (univ : Set ((Fin w.left.length → ℝ) ×
            (Fin w.right.length → ℝ)))} ∪
        ({a : Stage | (s : ℝ≥0∞) < a.life ∧ (a.W s, fun i => a.toDrive.left w i s,
          fun j => a.toDrive.right w j s) ∈ (univ : Set (ℝ × (Fin w.left.length → ℝ) ×
            (Fin w.right.length → ℝ)))}ᶜ ∩ {_a : Stage | (0 : ℝ) ∈ A}) := by
    ext a
    simp only [mem_preimage, Function.comp_apply, kpath, mem_union, mem_setOf_eq, mem_prod,
      mem_univ, and_true, mem_inter_iff, mem_compl_iff]
    by_cases h : (s : ℝ≥0∞) < a.life
    · simp [h]
    · simp [h]
  have hgen : ∀ A' : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)),
      MeasurableSet A' → MeasurableSet[pastσ w t] {a : Stage | (s : ℝ≥0∞) < a.life ∧
        (a.W s, fun i => a.toDrive.left w i s, fun j => a.toDrive.right w j s) ∈ A'} := by
    intro A' hA'
    unfold pastσ InteractingSLE.killedDrivingSigma
    exact MeasurableSpace.measurableSet_generateFrom ⟨s, hs, A', hA', rfl⟩
  rw [e]
  refine MeasurableSet.union (hgen _ (hA.prod MeasurableSet.univ))
    (MeasurableSet.inter (hgen _ MeasurableSet.univ).compl ?_)
  by_cases h0 : (0 : ℝ) ∈ A
  · simp only [h0, setOf_true]
    exact @MeasurableSet.univ Stage (pastσ w t)
  · simp only [h0, setOf_false]
    exact @MeasurableSet.empty Stage (pastσ w t)

/-- The initial stub of level `N` read off the killed driver. -/
def pstub (N : ℕ) (a : Stage) : Curve := G (rad N) (kpath a)

theorem measurable_pstub_past (w : Word) {t : ℝ≥0} (N : ℕ) (ht : (rad N ^ 2).toNNReal ≤ t) :
    Measurable[pastσ w t] (pstub N) := by
  have h1 : Measurable[pastσ w t, InteractingSLE.LP.ZeroOne.pathPast (rad N ^ 2).toNNReal]
      kpath :=
    fun A hA => measurable_kpath_past w t (InteractingSLE.LP.ZeroOne.pathPast_mono ht A hA)
  exact fun S hS => h1 (measurable_G_past (rad N) hS)

theorem measurable_pstub (N : ℕ) : Measurable (pstub N) :=
  fun S hS => past_le _ _ _ (measurable_pstub_past (Word.adjacent 0 0) N le_rfl hS)

/-- On a generated stage of infinite lifetime the past stub is the stub of the path. -/
theorem pstub_eq {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (N : ℕ) : pstub N a = stubSeq N a.path := by
  have hk : kpath a = a.W := funext fun s => by simp [kpath, hl]
  rw [pstub, hk, G_eq hg hl hW hw0 (rad_pos N) (rad_le_one N), PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
  rfl

/-! ### The terminal bridge from the restart -/

theorem prod_past_le (w : Word) (t : ℝ≥0) :
    (pastσ w t).prod (inferInstance : MeasurableSpace Curve) ≤
      (inferInstance : MeasurableSpace (Stage × Curve)) :=
  sup_le_sup (MeasurableSpace.comap_mono (past_le w t)) le_rfl

/-- **The terminal bridge at level `N` from a restart at a fixed time `t ≥ rad N ^ 2`.** The
restarted path is read by `Θ a` (measurable jointly with the past); the reading gives the
terminal germ of the reversed chord (`hpath`), and under the restart kernel it has the terminal
reference on germ sets (`hker`). -/
theorem hterm_of_restart (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (N : ℕ) {t : ℝ≥0}
    (ht : 0 < t) (hNt : (rad N ^ 2).toNNReal ≤ t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (Θ : Stage → Curve → Curve)
    (hΘ : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ p.1 p.2)
    (hpath : ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ a (rpath w t a) ∈ G))
    (hker : ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      rker hk.1 w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E)
    (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      ∫⁻ c, termRef k (w.total .right) (w.total .left) (Prod.mk (stubSeq N c) ⁻¹' E)
        ∂chordal k w := by
  set β := termRef k (w.total .right) (w.total .left) with hβ
  haveI : IsProbabilityMeasure β := isProbabilityMeasure_ref hk.1
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hch : chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    chordal_eq_raw hk.1 hw.1 hR
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have hY : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at hlife hpath hker
  have hlifeω := ae_of_ae_map hXm.aemeasurable hlife
  have hpathω := ae_of_ae_map hXm.aemeasurable hpath
  have hkerω := ae_of_ae_map hXm.aemeasurable hker
  -- the stub on almost every run
  have hstub : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧
      Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path ∧
      stubSeq N (X ω).path = pstub N (X ω) := by
    filter_upwards [hfg, hEv.2.2.2.2.2, hlifeω] with ω h hp hl
    exact ⟨hl, (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.2)).symm,
      (pstub_eq h.2 hl h.1.1 hp.1 N).symm⟩
  -- the past set
  set D : Set (Stage × Curve) := {p | (pstub N p.1, Θ p.1 p.2) ∈ E} with hDdef
  have h1 : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => pstub N p.1 := by
    intro S hS
    have e1 : (fun p : Stage × Curve => pstub N p.1) ⁻¹' S = (pstub N ⁻¹' S) ×ˢ univ := by
      ext p
      simp
    rw [e1]
    exact @MeasurableSet.prod Stage Curve (pastσ w t) _ _ _
      (measurable_pstub_past w N hNt hS) MeasurableSet.univ
  have hD : MeasurableSet[(pastσ w t).prod inferInstance] D := (h1.prodMk hΘ) hE
  have hDb : MeasurableSet D := prod_past_le w t D hD
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} :=
    hT.inter ((measurable_id.prodMk (measurable_rpath w t)) hDb)
  have hmk := markov_past hk.1 hw.1 ht hD
  -- the left side
  have hL : chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} := by
    rw [hch, Measure.map_apply hY (s := {c : Curve | (stubSeq N c, c.rev) ∈ E})
      ((measurable_stubRev N) hE), ← hlaw,
      Measure.map_apply hXm hSm]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hstub, hpathω] with ω h hp
    obtain ⟨hl, hc, hst⟩ := h
    have hmem := hp (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
    simp only [mem_preimage, mem_setOf_eq, hc, hst, hl, ENNReal.coe_lt_top, true_and, hDdef]
    exact hmem
  -- the right side
  have hβm : Measurable fun y : Curve => β (Prod.mk y ⁻¹' E) := measurable_measure_prodMk_left hE
  have hTae : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | (t : ℝ≥0∞) < a.life} := by
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hT).2 ?_
    filter_upwards [hlifeω] with ω hl
    show (t : ℝ≥0∞) < (X ω).life
    rw [hl]
    exact ENNReal.coe_lt_top
  rw [hL, hmk, Measure.restrict_eq_self_of_ae_mem hTae]
  have hR1 : ∫⁻ a, rker hk.1 w t a (Prod.mk a ⁻¹' D) ∂(e.law.map X) =
      ∫⁻ a, β (Prod.mk (pstub N a) ⁻¹' E) ∂(e.law.map X) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hker] with a ha
    exact ha (Prod.mk (pstub N a) ⁻¹' E) (hs _)
  rw [← hlaw, hR1, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
    (hβm.comp (measurable_pstub N)) hXm, hch,
    lintegral_map (f := fun c => β (Prod.mk (stubSeq N c) ⁻¹' E))
      (hβm.comp (measurable_stub _)) hY]
  refine lintegral_congr_ae ?_
  filter_upwards [hstub] with ω h
  obtain ⟨-, hc, hst⟩ := h
  simp only [Function.comp_apply, hc, hst]

/-! ### The restart kernel read in a chart keeping the target -/

/-- The restarted word has the final cumulatives of the word. -/
theorem total_reword (a : Stage) (w : Word) (t : ℝ≥0) (s : Side) :
    (a.reword w t).total s = w.total s := by
  cases s
  · show (∑ i : Fin (List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i)).length,
        ((List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i)).get i).2) =
      ∑ i : Fin w.left.length, w.ρL i
    simp only [List.get_ofFn]
    exact Fin.sum_congr' (fun i => w.ρL i) List.length_ofFn
  · show (∑ i : Fin (List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i)).length,
        ((List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i)).get i).2) =
      ∑ i : Fin w.right.length, w.ρR i
    simp only [List.get_ofFn]
    exact Fin.sum_congr' (fun i => w.ρR i) List.length_ofFn

/-- **The terminal identification under a chart keeping the target**: a legal word whose final
cumulatives are `u` (right) and `v` (left), read reversed in a chart keeping the target, has the
terminal reference on germ sets. -/
theorem chart_ident (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) {w' : Word}
    (hw' : w'.legal) (hid : TermIdent k w') (hL : w'.total .left = w.total .left)
    (hR : w'.total .right = w.total .right) {f : SphereMap}
    (hf : KeepsTarget k (w.total .right) (w.total .left) f) (G : Set Curve)
    (hG : Germ stubSeq G) :
    chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
      termRef k (w.total .right) (w.total .left) G := by
  obtain ⟨hfc, hft⟩ := hf
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw'.1
  haveI := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk.1
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk.1 (total_gt hw .right) (total_gt hw .left) T hT
  have hm : Measurable fun x : Curve => x.rev.map f :=
    (N61_1.measurable_cmap hfc).comp N17_2Rev.continuous_rev.measurable
  haveI : IsProbabilityMeasure ((chordal k w').map fun x : Curve => x.rev.map f) :=
    inferInstance
  have hval : ∀ G, Germ stubSeq G → ((chordal k w').map fun x : Curve => x.rev.map f) G =
      termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
    intro G hG
    have hGf := (hft G hG).1
    rw [Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]
    have e : (fun x : Curve => x.rev.map f) ⁻¹' G =
        Curve.rev ⁻¹' ((fun c : Curve => c.map f) ⁻¹' G) := rfl
    rw [e, hid _ hGf, hL, hR]
  have h := eq_of_null h01 (fun G hG h0 => by rw [hval G hG]; exact (hft G hG).2 h0) G hG
  rw [← h, Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]

/-- **The restart kernel has the terminal reference** when the restarted word is legal and the
reading of the restarted path is the reversal in a chart keeping the target. -/
theorem hker_of_ident (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hlegal : ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life → (a.reword w t).legal)
    (Θ : Stage → Curve → Curve)
    (hchart : ∀ᵐ a ∂stageLaw k w, ∃ f : SphereMap,
      KeepsTarget k (w.total .right) (w.total .left) f ∧ ∀ x, Θ a x = x.rev.map f) :
    ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      rker hk.1 w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
  filter_upwards [hlife, hlegal, hchart, ae_rker hk.1 hw.1 ht] with a hl hleg hch hr G hG
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨f, hf, hΘ⟩ := hch
  have e : Θ a = fun x : Curve => x.rev.map f := funext hΘ
  rw [← hr htl, e]
  exact chart_ident k w hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
    (total_reword a w t .right) hf G hG

/-! ### The node -/

/-- The reading of a restarted path at time `t`: reversed, in the zipping chart of the past. -/
def zipRead (t : ℝ≥0) (a : Stage) (x : Curve) : Curve := x.rev.map (a.zipChart t)

/-- **Node 6.3 from the restart at fixed times.** -/
theorem n6_3_of_restart (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hlegal : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, (t : ℝ≥0∞) < a.life →
      (a.reword w t).legal)
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => zipRead t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ zipRead t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w,
      KeepsTarget k (w.total .right) (w.total .left) (a.zipChart t)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_term k w hk hw fun N E hE hs => by
    have ht : 0 < (rad N ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
    refine hterm_of_restart k w hk hw N ht le_rfl hlife (zipRead _) (hΘ _ ht) (hpath _ ht)
      (hker_of_ident k w hk hw ht hlife hid (hlegal _ ht) (zipRead _) ?_) E hE hs
    filter_upwards [hchart _ ht] with a ha
    exact ⟨_, ha, fun x => rfl⟩

end IGBlueprint.Lib.N6_3
