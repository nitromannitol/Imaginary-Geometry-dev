import IGBlueprint.Lib.N37_4FinLns
import IGBlueprint.Lib.N37_4FinTop
import IGBlueprint.Lib.N27_6FinGeo

/-!
# Node 37.4: the closed pockets of the first ray as faces of the domain

`Rays U a`: the deterministic properties of the first ray which are used. `Rays.comp`: the part of a closed pocket in the domain is one
component of the domain off the ray. `Rays.valid`: with its opening and its closing it is a valid face.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {z : ℂ} {U : Window} {a : Ray}

/-- **The deterministic properties of a ray of the domain.** -/
structure Rays (U : Window) (a : Ray) : Prop where
  fine : N28_2Fin.Fine U a
  zero : (0 : ℂ) ∈ points U
  conn : IsPreconnected (points U)
  mate : ∀ T ∈ Alive U a, ∃ e, Mate U a T e
  esc : ∀ K ⊆ points U, IsCompact K → ∃ T ∈ Alive U a, ∀ t ∈ Alive U a, T < t → posAt U a t ∉ K

namespace Rays
variable (r : Rays U a)
include r

theorem range_iff {w : ℂ} : w ∈ Ray.rangeAt U 0 a ↔ w = 0 ∨ ∃ t ∈ Alive U a, w = posAt U a t := by
  refine ⟨N27_6Fin.range_zero r.fine, ?_⟩
  rintro (rfl | ⟨t, ht, rfl⟩)
  · refine mem_iUnion.2 ⟨0, ?_⟩
    have h1 : (Ray.geometry U 0 a 0).finiteTrace = (· + (0 : ℂ)) '' (a 0).trace (Ray.endTime U a 0) := by
      have := N25_1Fin.finiteTrace_prefix (r.fine.walks.frozen 0) (r.fine.walks.continuous_η 0) (r.fine.walks.geo 0).1 0
      unfold Ray.geometry
      rw [N25_6Fin.around_zero]
      exact this
    rw [h1]
    exact ⟨0, Or.inl rfl, add_zero _⟩
  · exact N27_6Fin.posAt_range r.fine ht

variable (m : Mate U a T e)
include m

theorem trace_range : e.trace T ⊆ Ray.rangeAt U 0 a := by
  rw [m.trace r.fine]
  rintro _ (rfl | ⟨t, ht, rfl⟩)
  · exact r.range_iff.2 (Or.inl rfl)
  · exact r.range_iff.2 (Or.inr ⟨t, N28_2Fin.low_alive m.live ht, rfl⟩)

theorem trace_sub : e.trace T ⊆ points U := by
  rw [m.trace r.fine]
  rintro _ (rfl | ⟨t, ht, rfl⟩)
  · exact r.zero
  · exact r.fine.walks.pos_mem (N28_2Fin.low_alive m.live ht)

omit r in
theorem _root_.IGBlueprint.Lib.N37_4Fin.Mate.trace_compact : IsCompact (e.trace T) := N28_1Fin.isCompact_trace m.ln.fine.gen T

variable (P : Pck e T s₀ s₁ t₀ t₁)
include P

/-- The ray does not visit a closed pocket. -/
theorem reg_off : Disjoint (reg e s₀ s₁ t₀ t₁) (Ray.rangeAt U 0 a) := by
  refine disjoint_left.2 fun w hw hwr => ?_
  rcases r.range_iff.1 hwr with rfl | ⟨t, ht, rfl⟩
  · exact disjoint_left.1 (P.reg_trace m.ln) hw (Or.inl rfl)
  · rcases le_total t T with h | h
    · rw [m.eta r.fine h] at hw
      exact disjoint_left.1 (P.reg_trace m.ln) hw (mem_trace_of h)
    · obtain ⟨e', m'⟩ := r.mate t ht
      obtain ⟨P', hr⟩ := m.pck m' h P
      rw [← hr, m'.eta r.fine le_rfl] at hw
      exact disjoint_left.1 (P'.reg_trace m'.ln) hw (mem_trace_of le_rfl)

/-- **The part of the pocket in the domain is a component of the domain off the ray.** -/
theorem comp (hz : z ∈ reg e s₀ s₁ t₀ t₁ ∩ points U) :
    connectedComponentIn (points U \ Ray.rangeAt U 0 a) z = reg e s₀ s₁ t₀ t₁ ∩ points U := by
  have hzr := disjoint_left.1 (r.reg_off m P) hz.1
  have hin : ∀ {S : Set ℂ}, S ⊆ points U \ e.trace T → connectedComponentIn S z ⊆ reg e s₀ s₁ t₀ t₁ ∩ points U := by
    intro S hS w hw
    refine ⟨?_, (hS (connectedComponentIn_subset _ _ hw)).1⟩
    rw [← P.comp m.ln hz.1]
    exact connectedComponentIn_mono _ (fun y hy => (hS hy).2) hw
  refine Subset.antisymm (hin fun w hw => ⟨hw.1, fun h => hw.2 (r.trace_range m h)⟩) fun w hw => ?_
  have h1 : w ∈ connectedComponentIn (points U \ (e.trace T ∪ ∅)) z := by
    refine sep m.trace_compact (r.trace_sub m) (by rw [union_empty]; exact U.isOpen.isClosed_compl)
      (by rw [inter_empty]; exact isPreconnected_empty) ?_ ?_
    · rw [P.comp m.ln hz.1]; exact hw.1
    · rw [sdiff_empty]; exact r.conn.subset_connectedComponentIn hz.2 Subset.rfl hw.2
  rw [union_empty] at h1
  have hz1 : z ∈ points U \ e.trace T := ⟨hz.2, fun h => hzr (r.trace_range m h)⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz1) (fun y hy => ?_) h1
  have hy' := hin Subset.rfl hy
  exact ⟨hy'.2, disjoint_left.1 (r.reg_off m P) hy'.1⟩

omit r m in
theorem _root_.IGBlueprint.Lib.N37_4Fin.Pck.pinch₁ : e.tipLog (lt s₁) = deck 1 (e.tipLog (lt t₁)) := by
  have h1 := P.cell.closing
  rw [lineArc_mid ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩, lineArc_mid ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩] at h1
  exact pk_injective h1

omit r m in
theorem _root_.IGBlueprint.Lib.N37_4Fin.Pck.zero_iff (h : Ln e) : s₀ = 0 ↔ t₀ = 0 := by
  have h1 := P.cell.opening
  constructor
  · rintro rfl
    refine lineArc_injOn h.line' P.cell.t0I ⟨le_rfl, zero_le_one⟩ ?_
    rw [← h1, lineArc_zero, lineArc_zero]
  · rintro rfl
    refine lineArc_injOn h.fine.line P.cell.s0I ⟨le_rfl, zero_le_one⟩ ?_
    rw [h1, lineArc_zero, lineArc_zero]

omit r m in
theorem _root_.IGBlueprint.Lib.N37_4Fin.Pck.pinch₀ (h : Ln e) (h0 : s₀ ≠ 0) :
    s₀ ∈ Ioo (0 : ℝ) 1 ∧ t₀ ∈ Ioo (0 : ℝ) 1 ∧ e.tipLog (lt s₀) = deck 1 (e.tipLog (lt t₀)) := by
  have hs : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.lt_of_ne h0.symm, P.cell.slt.trans P.s1⟩
  have ht : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.lt_of_ne fun h' => h0 ((P.zero_iff h).2 h'.symm), P.cell.tlt.trans P.t1⟩
  have h1 := P.cell.opening
  rw [lineArc_mid hs, lineArc_mid ht] at h1
  exact ⟨hs, ht, pk_injective h1⟩

end Rays

/-- The opening of a cell. -/
def opn (s₀ t₀ : ℝ) : Option (ℝ × ℝ) := if s₀ = 0 then none else some (lt s₀, lt t₀)

theorem agrees_to {l : Lens} {b c : Passage} {s : Side} (hx : ∀ x ∈ s.ray, ∃ u ≤ T, l.liftMap ((x : ℝ) : ℂ) = b.pos u)
    (hI : ∀ t ≤ T, t ∈ b.I) (hI' : ∀ t ≤ T, t ∈ c.I) (hj : InjOn c.pos c.I) (hpos : ∀ t ≤ T, c.pos t = b.pos t)
    (harg : ∀ s t, s < t → t ≤ T → c.arg s t = b.arg s t) (h : l.agrees b s) : l.agrees c s := by
  have key : ∀ x ∈ s.ray, ∀ u ∈ c.I, l.liftMap ((x : ℝ) : ℂ) = c.pos u → u ≤ T ∧ l.liftMap ((x : ℝ) : ℂ) = b.pos u := by
    intro x hxs u hu he
    obtain ⟨v, hv, hve⟩ := hx x hxs
    rw [hve, ← hpos v hv] at he
    rw [← hj (hI' v hv) hu he]; exact ⟨hv, hve⟩
  intro u hu v hv huv x hxs y hys h1 h2
  obtain ⟨-, h1'⟩ := key x hxs u hu h1
  obtain ⟨hvT, h2'⟩ := key y hys v hv h2
  rw [harg u v huv hvT]
  exact h u (hI u (huv.le.trans hvT)) v (hI v hvT) huv x hxs y hys h1' h2'

theorem opn_some {s₀ t₀ : ℝ} {u : ℝ × ℝ} (h : opn s₀ t₀ = some u) : s₀ ≠ 0 ∧ u = (lt s₀, lt t₀) := by
  unfold opn at h
  split_ifs at h with h0
  exact ⟨h0, (Option.some.inj h).symm⟩

theorem opn_none {s₀ t₀ : ℝ} (h : opn s₀ t₀ = none) : s₀ = 0 := by
  unfold opn at h
  split_ifs at h with h0
  exact h0

/-- **The sealed lens of a closed pocket.** -/
theorem Rays.sealed (r : Rays U a) (m : Mate U a T e) (P : Pck e T s₀ s₁ t₀ t₁) (p : Seed) {C : Window}
    (hC : points C = reg e s₀ s₁ t₀ t₁ ∩ points U) :
    ∃ l, (⟨C, opn s₀ t₀, some (lt s₁, lt t₁)⟩ : SlitFace).sealed p U a (lt s₁, lt t₁) l := by
  obtain ⟨l, hb, hsc, hdom, hen, hex⟩ := P.lens m.ln p
  have hf := m.ln.fine
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
  have hphys : l.physical = reg e s₀ s₁ t₀ t₁ := by unfold Lens.physical; rw [hdom]; rfl
  have hen' : l.entry = pt (lineArc (deck 1 ∘ e.tipLog) t₀) := by rw [hen, P.cell.opening]
  have hex' : l.exit = pt (lineArc (deck 1 ∘ e.tipLog) t₁) := by rw [hex, P.cell.closing]
  -- the two lines
  have key : ∀ (j : ℤ) (s : Side) (u₀ u₁ : ℝ), 0 ≤ u₀ → u₀ < u₁ → u₁ < 1 → lt u₁ ≤ T → ProperLine (deck j ∘ e.tipLog) →
      l.entry = pt (lineArc (deck j ∘ e.tipLog) u₀) → l.exit = pt (lineArc (deck j ∘ e.tipLog) u₁) →
      ((sheets p 0 e.sequence j).packedLine.between l.entry l.exit).openTrace = bank l.chart s → l.agrees (sheets p 0 e.sequence j) s →
      (((Passage.logLine U a p 0 j).packedTo (lt u₁)).precedes l.entry l.exit ∧
        (((Passage.logLine U a p 0 j).packedTo (lt u₁)).between l.entry l.exit).openTrace = bank l.chart s) ∧
        l.agrees (Passage.logLine U a p 0 j) s := by
    intro j s u₀ u₁ h0 h01 h1 hT hl e0 e1 hbk hag
    obtain ⟨a1, a2, a3⟩ := sheet_line hf p 0 j
    have hl' : ProperLine (sheets p 0 e.sequence j).pos := by rw [a2]; exact hl
    have hpos : ∀ t ≤ T, (Passage.logLine U a p 0 j).pos t = (sheets p 0 e.sequence j).pos t := fun t ht => by
      rw [a2]; show deck j (Ray.logPath U a t) = deck j (e.tipLog t); rw [m.pos t ht]
    have hu0 : u₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h1.le⟩
    have hu1 : u₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le, h1.le⟩
    have hbk' : bank l.chart s = pt '' (lineArc (sheets p 0 e.sequence j).pos '' Ioo u₀ u₁) := by
      rw [← hbk, e0, e1, ← a2]; exact (between_eq hl' hu0 hu1 h01).2
    have hw := wall_to hl' h0 h01 h1
    rw [packedTo_congr fun t ht => hpos t (ht.trans hT)]
    refine ⟨by rw [e0, e1, ← a2, hbk'];exact hw, ?_⟩
    refine agrees_to (T := T) (b := sheets p 0 e.sequence j) (fun x hx => ?_) (fun t _ => by rw [a1]; trivial)
      (fun t ht => N28_2Fin.low_alive m.live ht) (r.fine.logArc j).inj hpos (fun s t hst ht => ?_) hag
    · have h3 : l.chart (realPt x) ∈ bank l.chart s := mem_image_of_mem _ (mem_image_of_mem _ hx)
      rw [hbk'] at h3
      obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := h3
      have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans h1⟩
      refine ⟨lt u, (lt_strictMono huI ⟨h0.trans_lt h01, h1⟩ hu.2).le.trans hT, ?_⟩
      show unpack (l.chart (realPt x)) = _
      rw [← he, lineArc_mid huI, unpack_pk]
    · rw [a3]; exact m.arg j s t hst ht
  have hz : deck 0 ∘ e.tipLog = e.tipLog := N29_7Fin.deck_zero_fun _
  have k0 := key 0 .right s₀ s₁ P.cell.s0 P.cell.slt P.s1 P.st (by rw [hz]; exact hf.line) (by rw [hz]; exact hen) (by rw [hz]; exact hex)
    hb.1.2.2.2.2.1 hb.2.1
  have k1 := key 1 .left t₀ t₁ P.cell.t0 P.cell.tlt P.t1 P.tt m.ln.line' hen' hex' hb.1.2.2.2.2.2 hb.2.2
  refine ⟨l, hb.1.1, ⟨k0.2, k1.2⟩, hsc, ⟨k0.1.1, k1.1.1, k0.1.2, k1.1.2⟩, fun u hu => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, rfl⟩ := opn_some hu
    obtain ⟨h1, -, -⟩ := P.pinch₀ m.ln h0
    rw [hen, lineArc_mid h1, packed_eq, m.pos _ ((lt_strictMono h1 hs1 P.cell.slt).le.trans P.st)]
  · rw [hen, opn_none h, lineArc_zero]
  · rw [hex, lineArc_mid hs1, packed_eq, m.pos _ P.st]
  · refine (bijOn_gap hf.line m.ln.below).injOn.mono fun w hw => ?_
    rw [hdom] at hw
    obtain ⟨y, hy, he⟩ := P.cell.inside_gap hf.line m.ln.line' m.ln.below hw
    exact pk_injective he ▸ hy
  · show Disjoint l.physical _
    rw [hphys]; exact r.reg_off m P
  · rw [hphys]; exact hC



/-- **A closed pocket is a valid face.** -/
theorem Rays.valid (r : Rays U a) (m : Mate U a T e) (P : Pck e T s₀ s₁ t₀ t₁) (p : Seed) {C : Window}
    (hC : points C = reg e s₀ s₁ t₀ t₁ ∩ points U) (hne : (points C).Nonempty) :
    (⟨C, opn s₀ t₀, some (lt s₁, lt t₁)⟩ : SlitFace).valid p U a := by
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
  have hpin : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, lt s ≤ T → lt t ≤ T → e.tipLog (lt s) = deck 1 (e.tipLog (lt t)) →
      pinchAt U a (lt s, lt t) := fun s _ t _ hsT htT he =>
    ⟨N28_2Fin.low_alive m.live hsT, N28_2Fin.low_alive m.live htT, by
      show Ray.logPath U a (lt s) = deck 1 (Ray.logPath U a (lt t)); rw [m.pos _ hsT, m.pos _ htT]; exact he⟩
  obtain ⟨z, hz⟩ := hne
  refine ⟨⟨z, ?_, ?_⟩, fun u hu => ?_, fun v hv => ⟨?_, fun u hu => ?_, ?_⟩, ?_, fun h => by simp at h⟩
  · have := hC ▸ hz
    exact ⟨this.2, disjoint_left.1 (r.reg_off m P) this.1⟩
  · rw [r.comp m P (hC ▸ hz)]; exact hC
  · obtain ⟨h0, rfl⟩ := opn_some hu
    obtain ⟨h1, h2, h3⟩ := P.pinch₀ m.ln h0
    exact hpin _ h1 _ h2 ((lt_strictMono h1 hs1 P.cell.slt).le.trans P.st) ((lt_strictMono h2 ht1 P.cell.tlt).le.trans P.tt) h3
  · obtain rfl := (Option.some.inj hv).symm
    exact hpin _ hs1 _ ht1 P.st P.tt P.pinch₁
  · obtain rfl := (Option.some.inj hv).symm
    obtain ⟨h0, rfl⟩ := opn_some hu
    obtain ⟨h1, h2, -⟩ := P.pinch₀ m.ln h0
    exact ⟨lt_strictMono h1 hs1 P.cell.slt, lt_strictMono h2 ht1 P.cell.tlt⟩
  · obtain rfl := (Option.some.inj hv).symm
    exact r.sealed m P p hC
  · rintro ⟨⟨u, v⟩, ⟨-, -, h3⟩, ⟨h4, h5⟩, h6, h7⟩
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt v
    have h5' : lt s < lt s₁ := by simpa [SlitFace.time, Side.select] using h5 _ rfl
    have h7' : lt t < lt t₁ := by simpa [SlitFace.time, Side.select] using h7 _ rfl
    have hss : s < s₁ := (lt_strictMono.lt_iff_lt hs hs1).1 h5'
    have hs0 : s₀ < s := by
      rcases P.cell.s0.eq_or_lt with h | h
      · rw [← h]; exact hs.1
      · have h4' : lt s₀ < lt s := by simpa [SlitFace.time, Side.select] using h4 _ (ite_eq_right h.ne')
        exact (lt_strictMono.lt_iff_lt ⟨h, P.cell.slt.trans P.s1⟩ hs).1 h4'
    refine P.cell.free s ⟨hs0, hss⟩ t (Ioo_subset_Icc_self ht) ?_
    have h3 : Ray.logPath U a (lt s) = deck 1 (Ray.logPath U a (lt t)) := h3
    rw [m.pos _ (h5'.le.trans P.st), m.pos _ (h7'.le.trans P.tt)] at h3
    rw [lineArc_mid hs, lineArc_mid ht]
    exact congrArg pk h3

end IGBlueprint.Lib.N37_4Fin
