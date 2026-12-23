import IGBlueprint.Lib.N77_5FinFstCut
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N29_11LiftRules

/-!
# Node 77.5, `KeepStep`: the chord in a lens and the line

`Cl l b Z τ`: the interior times of the chord `Z = l.traversal b.packedLine` are the times `τ` of the line `b`, in the same order.
`agree`: if the points of the line `b` in the lenses, at the times in `J`, are on the line `b₁`, then `b` is on `b₁` for all times in `J`.
`key_eq`, `key_low`, `key_high`: this holds in a lens with equal chords, and before and after a cut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

variable {a b b₁ : Passage} {l : Lens} {Z Z₁ : Curve} {τ τ₁ : ℝ → ℝ}

/-- The times of the chord on the line. -/
structure Cl (l : Lens) (b : Passage) (Z : Curve) (τ : ℝ → ℝ) : Prop where
  mono : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u ≤ v → τ u ≤ τ v
  val : ∀ u ∈ Ioo (0 : ℝ) 1, pt (value (Z.run u)) = Z.run u ∧ value (Z.run u) ∈ closure H \ {0}
  lift : ∀ u ∈ Ioo (0 : ℝ) 1, l.liftMap (value (Z.run u)) = b.pos (τ u)
  onto : ∀ t, b.pos t ∈ points l.dom → ∃ u ∈ Ioo (0 : ℝ) 1, τ u = t
  inner : ∀ u ∈ Icc (0 : ℝ) 1, value (Z.run u) ≠ 0 → u ∈ Ioo (0 : ℝ) 1

theorem exists_cl (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : ∃ τ, Cl l b (l.traversal b.packedLine) τ := by
  have hpart := N77_1Fin.Lin.part h
  have hb := h.lg
  have hL := N77_1Fin.Lin.lift_ok h hl
  obtain ⟨s₀,s₁,t₀',t₁',-,hen,hex,-⟩ := cell_of_incident (c := a.translate 1) h.lf rfl (N77_1Fin.Lin.below h) hl
  obtain ⟨t₀,ht₀,t₁,ht₁,ht,-,-,hen',hex',hback⟩ := middle_times hb hpart hl hen hex (N77_5Second.entry_ne_exit hl.1)
  have hcr := (hpart.2.2.2.2.2.1 l hl).2.1
  have hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc b.pos t) ∈ closure l.room := by
    intro t ht'
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hen',hex',(between_eq hb ht₀ ht₁ ht).1]; exact ⟨_,⟨t,ht',rfl⟩,rfl⟩
    rw [hcr] at h1; exact h1.2
  obtain ⟨χ,hχ⟩ := exists_trav hl.1 hb ht₀ ht₁ ht hen' hex' hin
  set Z := l.traversal b.packedLine with hZ
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hmem : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨ht₀.1.trans_lt (hχ.zero ▸ hχ.mono m0 (Ioo_subset_Icc_self hu) hu.1),
      (hχ.one ▸ hχ.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁.2⟩
  refine ⟨fun u => N29_5Fin.lt (χ u),fun u hu v hv huv => lt_strictMono.monotoneOn (hmem u hu) (hmem v hv)
    (hχ.mono.monotoneOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv),fun u hu => ⟨?_,hχ.mem u hu⟩,
    fun u hu => hχ.lift u hu,fun t ht' => ?_,fun u hu h0 => ⟨?_,?_⟩⟩
  · have h1 : Z.run u ≠ pole := fun h2 => (hχ.mem u hu).2 (by
      show value (Z.run u) = 0
      rw [h2]; rfl)
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    rw [←hw]; rfl
  · have hx := N29_8Geo.il_mem t
    have h1 : pt (lineArc b.pos (N29_8Geo.il t)) = packed (b.pos t) := by
      rw [lineArc_mid hx,N29_8Geo.lt_il]; rfl
    have h2 : pt (lineArc b.pos (N29_8Geo.il t)) ∈ l.room := by rw [h1]; exact mem_image_of_mem _ ht'
    have h3 := hback _ (Ioo_subset_Icc_self hx) (subset_closure h2)
    -- the ends of the lens are on the walls
    have hoff : ∀ x : Sph, x ∈ l.room → x ≠ l.entry ∧ x ≠ l.exit := by
      intro x hx'
      obtain ⟨w,hw,rfl⟩ := hx'
      have key : ∀ y : Sph, y ∈ a.packedLine.trace → packed w ≠ y := by
        rintro y hy rfl
        obtain ⟨r,hr⟩ : w ∈ range a.pos := by
          rcases N34_3.packedLine_trace_sub (a := a) ⟨h.lf.cont,h.lf.inj,h.lf.lo,h.lf.hi⟩ hy with (h5 | h5) | ⟨y,hy',e⟩
          · exact absurd h5 (N34_3.packed_ne_pt w (s := -1) (by norm_num) ∘ fun e => by simpa using e)
          · exact absurd h5 (N34_3.packed_ne_pt w (s := 1) (by norm_num) ∘ fun e => by simpa using e)
          · exact N34_3.packed_injective e ▸ hy'
        exact (N77_1Fin.Lin.dom_off h hl hw r).1 hr.symm
      exact ⟨key _ hl.2.2.1.1,key _ hl.2.2.1.2.1⟩
    obtain ⟨e1,e2⟩ := hoff _ h2
    have h4 : N29_8Geo.il t ∈ Ioo (χ 0) (χ 1) := by
      rw [hχ.zero,hχ.one]
      exact ⟨lt_of_le_of_ne h3.1 fun h5 => e1 (by rw [hen',h5]),lt_of_le_of_ne h3.2 fun h5 => e2 (by rw [hex',h5])⟩
    obtain ⟨u,hu,hut⟩ := intermediate_value_Ioo zero_le_one hχ.cont h4
    exact ⟨u,hu,by simp only [hut]; exact N29_8Geo.lt_il t⟩
  · refine lt_of_le_of_ne hu.1 fun h1 => h0 ?_
    rw [←h1]; exact hχ.start
  · refine lt_of_le_of_ne hu.2 fun h1 => h0 ?_
    rw [h1]
    by_contra h2
    have h3 : Z.run 1 ≠ pole := fun h4 => h2 (by rw [h4]; rfl)
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.1 h3
    have h4 : ContinuousAt value (Z.run 1) := by rw [←hw]; exact N1_1.continuousAt_value w
    have h5 : Tendsto (fun u => ‖value (Z.run u)‖) (𝓝[<] 1) (𝓝 ‖value (Z.run 1)‖) :=
      ((h4.comp (N17_2Window.continuous_run Z).continuousAt).norm.tendsto).mono_left nhdsWithin_le_nhds
    exact not_tendsto_nhds_of_tendsto_atTop hχ.far _ h5

/-- A point of both chords is on both lines. -/
theorem Cl.common (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h : Z.run u ∈ Z₁.trace) :
    b.pos (τ u) ∈ range b₁.pos := by
  obtain ⟨v,hv,he⟩ := h
  have h1 : v ∈ Ioo (0 : ℝ) 1 := C₁.inner v hv (by rw [he]; exact (C.val u hu).2.2)
  exact ⟨τ₁ v,by rw [←C₁.lift v h1,he,C.lift u hu]⟩

/-- An interior point of the chord on the plane. -/
theorem Cl.half (C : Cl l b Z τ) (hL : LiftOK l) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : Z.run u ∈ half) :
    u ∈ Ioo (0 : ℝ) 1 ∧ expPacked (l.chart (Z.run u)) = pt (Complex.exp (b.pos (τ u))) := by
  obtain ⟨z,hz,he⟩ := h
  have h0 : value (Z.run u) ≠ 0 := by
    rw [←he]
    rintro (h1 : z = 0)
    rw [h1] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have hu' := C.inner u hu h0
  obtain ⟨h1,h2⟩ := C.val u hu'
  refine ⟨hu',?_⟩
  rw [←C.lift u hu',←h1,hL.chart _ h2]
  exact N34_5FinPrj.expPacked_pk _

/-- **A line which is on another line in the lenses is on it everywhere.** -/
theorem agree {ι : Type} {L : ι → Lens} (T : N77_5Second.Triple a b (a.translate 1)) (hb₁ : ProperLine b₁.pos)
    (hL : ∀ U, IsComp (a.gapRegion (a.translate 1)) U → ∃ i, points (L i).dom = U) {J : Set ℝ} (hJ : J ⊆ closure (interior J))
    (key : ∀ t ∈ J, ∀ i, b.pos t ∈ points (L i).dom → b.pos t ∈ range b₁.pos) : b.pos '' J ⊆ range b₁.pos := by
  have hb := N77_5Second.pl T.hb
  have hc : IsClosed (b.pos ⁻¹' range b₁.pos) := (N29_11.isClosed_range_line hb₁).preimage hb.cont
  suffices h : interior J ⊆ b.pos ⁻¹' range b₁.pos by
    exact image_subset_iff.2 (hJ.trans (closure_minimal h hc))
  intro t ht
  rw [←hc.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ,hδ,h1⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  have hm : 0 < min (ε/2) (δ/2) := by positivity
  obtain ⟨x,hx,hg⟩ := N77_5Second.exists_gap T (show t < t+min (ε/2) (δ/2) by linarith)
  have hd : dist t x ≤ min (ε/2) (δ/2) := by rw [dist_comm,Real.dist_eq,abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  have hxJ : x ∈ J := interior_subset (h1 (mem_ball'.2 (hd.trans_lt ((min_le_right _ _).trans_lt (by linarith)))))
  obtain ⟨i,hi⟩ := hL _ ⟨_,hg,rfl⟩
  exact ⟨x,key x hxJ i (hi ▸ mem_connectedComponentIn hg),hd.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩

/-- A lens with the same chord. -/
theorem key_eq (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) (h : Z₁ = Z) {t : ℝ} (ht : b.pos t ∈ points l.dom) :
    b.pos t ∈ range b₁.pos := by
  obtain ⟨u,hu,rfl⟩ := C.onto t ht
  exact C.common C₁ hu (h ▸ ⟨u,Ioo_subset_Icc_self hu,rfl⟩)

/-- **A lens with a cut, before the cut.** All points of the line up to the time `T` are in `S`, and the cut is not in `S`. -/
theorem key_low (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) (hL : LiftOK l) {S : Region} {T σ σ₁ : ℝ}
    (hS : ∀ t ≤ T, pt (Complex.exp (b.pos t)) ∈ S) (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hh : Z.run σ ∈ IGBlueprint.half)
    (hn : expPacked (l.chart (Z.run σ)) ∉ S) (he : Z₁.part 0 σ₁ = Z.part 0 σ) {t : ℝ} (htT : t ≤ T) (ht : b.pos t ∈ points l.dom) :
    b.pos t ∈ range b₁.pos := by
  obtain ⟨u,hu,rfl⟩ := C.onto t ht
  obtain ⟨h1,h2⟩ := C.half hL hσ hh
  rw [h2] at hn
  have h3 : u ≤ σ := by
    by_contra h4
    exact hn (hS _ ((C.mono σ h1 u hu (not_le.1 h4).le).trans htT))
  refine C.common C₁ hu ?_
  have h4 : Z.run u ∈ (Z.part 0 σ).trace := by
    rw [N47_3Fin.trace_part Z le_rfl hσ.1 hσ.2]; exact ⟨u,⟨hu.1.le,h3⟩,rfl⟩
  rw [←he,N47_3Fin.trace_part Z₁ le_rfl hσ₁.1 hσ₁.2] at h4
  exact image_mono (Icc_subset_Icc_right hσ₁.2) h4

/-- **A lens with a cut, after the cut.** -/
theorem key_high (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) (hL : LiftOK l) {S : Region} {T σ σ₁ : ℝ}
    (hS : ∀ t, T ≤ t → pt (Complex.exp (b.pos t)) ∈ S) (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hh : Z.run σ ∈ IGBlueprint.half)
    (hn : expPacked (l.chart (Z.run σ)) ∉ S) (he : Z₁.part σ₁ 1 = Z.part σ 1) {t : ℝ} (htT : T ≤ t) (ht : b.pos t ∈ points l.dom) :
    b.pos t ∈ range b₁.pos := by
  obtain ⟨u,hu,rfl⟩ := C.onto t ht
  obtain ⟨h1,h2⟩ := C.half hL hσ hh
  rw [h2] at hn
  have h3 : σ ≤ u := by
    by_contra h4
    exact hn (hS _ (htT.trans (C.mono u hu σ h1 (not_le.1 h4).le)))
  refine C.common C₁ hu ?_
  have h4 : Z.run u ∈ (Z.part σ 1).trace := by
    rw [N47_3Fin.trace_part Z hσ.1 hσ.2 le_rfl]; exact ⟨u,⟨h3,hu.2.le⟩,rfl⟩
  rw [←he,N47_3Fin.trace_part Z₁ hσ₁.1 hσ₁.2 le_rfl] at h4
  exact image_mono (Icc_subset_Icc_left hσ₁.1) h4

end IGBlueprint.Lib.N77_5FinFst
