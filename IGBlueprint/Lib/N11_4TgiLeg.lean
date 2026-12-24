import IGBlueprint.Lib.N11_4TffCmp
import IGBlueprint.Lib.N11_4SrgCom
import IGBlueprint.Lib.N11_4AvtJoin

/-! # Node 11.4, `ExitStep`: a way through the domain, seen in the chart

`pre d β S`: the closure of the preimage of the piece `β '' S`. It is connected, its image stays in every closed set which holds the piece, and where the piece leaves the
domain it comes to the line at a point with the same image (`pre_end`). `exit_core`: a way from the tip in the closed set `C`, then a second one from its end to the line, then the line. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tff

variable {d : ChordData} {β q : ℝ → Sph} {S : Set ℝ} {C : Set Sph}

/-- The preimage of a piece, with its ends. -/
def pre (d : ChordData) (β : ℝ → Sph) (S : Set ℝ) : Set Sph := closure (InverseOn d.f half '' (β '' S))

theorem pre_conn (hd : d.good) (hS : IsPreconnected S) (hc : ContinuousOn β S) (h : MapsTo β S d.region) : IsPreconnected (pre d β S) :=
  ((hS.image _ hc).image _ ((inv_cont hd).mono h.image_subset)).closure

theorem pre_half (h : MapsTo β S d.region) : InverseOn d.f half '' (β '' S) ⊆ half := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact (inv_mem (h ht)).1

theorem pre_sub (h : MapsTo β S d.region) : pre d β S ⊆ closure half := closure_mono (pre_half h)

theorem pre_mem {t : ℝ} (ht : t ∈ S) : InverseOn d.f half (β t) ∈ pre d β S := subset_closure ⟨_, ⟨t, ht, rfl⟩, rfl⟩

theorem pre_map (hd : d.good) (h : MapsTo β S d.region) (hC : IsClosed C) (hs : MapsTo β S C) : ∀ p ∈ pre d β S, d.f p ∈ C := by
  intro p hp
  have h1 := ((chart_cont hd p (pre_sub h hp)).mono ((pre_half h).trans subset_closure)).mem_closure_image hp
  refine closure_minimal ?_ hC h1
  rintro _ ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
  rw [(inv_mem (h ht)).2]; exact hs ht

/-- **Where the piece leaves the domain its preimage comes to the line.** -/
theorem pre_end (hd : d.good) (h : MapsTo β S d.region) {b : ℝ} (hb : b ∈ closure S) (hc : ContinuousWithinAt β S b) (hn : β b ∉ d.region) :
    ∃ p ∈ pre d β S, p ∈ closure half ∧ p ∉ half ∧ d.f p = β b := by
  have : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.1 hb
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝[S] b)
  have hS : S ∈ (U : Filter ℝ) := hU self_mem_nhdsWithin
  have hK : IsCompact (pre d β S) := isClosed_closure.isCompact
  have hm : (fun t => InverseOn d.f half (β t)) ⁻¹' pre d β S ∈ U := mem_of_superset hS fun t (ht : t ∈ S) => pre_mem ht
  obtain ⟨p, hp, hl⟩ := hK.ultrafilter_le_nhds' (U.map fun t => InverseOn d.f half (β t)) hm
  have hl' : Tendsto (fun t => InverseOn d.f half (β t)) U (𝓝 p) := hl
  have hcl := pre_sub h hp
  have h2 : Tendsto (fun t => InverseOn d.f half (β t)) U (𝓝[closure half] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hl', mem_of_superset hS fun t ht => subset_closure (inv_mem (h ht)).1⟩
  have h3 : Tendsto (fun t => d.f (InverseOn d.f half (β t))) U (𝓝 (d.f p)) := (chart_cont hd p hcl).tendsto.comp h2
  have h4 : Tendsto β U (𝓝 (d.f p)) := h3.congr' (mem_of_superset hS fun t ht => (inv_mem (h ht)).2)
  have e : d.f p = β b := tendsto_nhds_unique h4 (hc.tendsto.mono_left hU)
  exact ⟨p, hp, hcl, fun k => hn (e ▸ chart_mem k), e⟩

/-! ## The line -/

/-- The line on the side `s` from `y` to the pole. -/
theorem out_ray (s : Side) (y : ℝ) : ∃ R : Set Sph, IsPreconnected R ∧ R ⊆ closure half ∧ realPt (s.sign * y) ∈ R ∧ pole ∈ R ∧
    ∀ p ∈ R, p = pole ∨ ∃ y', y ≤ y' ∧ p = realPt (s.sign * y') := by
  have e : ∀ r : ℝ, s.opp.sign * r = s.sign * -r := fun r => by cases s <;> simp [Side.opp, Side.sign]
  refine ⟨N11_4Srg.bk s.opp (-y), N11_4Srg.bk_conn _ _, N11_4Srg.bk_cl _ _, Or.inr ⟨-y, le_rfl, ?_⟩, Or.inl rfl, ?_⟩
  · rw [e, neg_neg]
  · rintro p (rfl | ⟨r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨-r, by linarith, by rw [e]⟩

theorem bdry_cases {p : Sph} (h : p ∈ closure half) (h' : p ∉ half) : p = pole ∨ ∃ (s : Side) (y : ℝ), 0 ≤ y ∧ p = realPt (s.sign * y) := by
  by_cases hp : p = pole
  · exact Or.inl hp
  · obtain ⟨y, rfl⟩ := bdry_real h h' hp
    rcases le_total 0 y with k | k
    · exact Or.inr ⟨.right, y, k, by simp [Side.sign]⟩
    · exact Or.inr ⟨.left, -y, by linarith, by simp [Side.sign]⟩

/-- From a point `w` of the bank on the line of the chart stays in `C`. -/
def Out (d : ChordData) (C : Set Sph) (w : Sph) : Prop :=
  ∀ (s : Side) (y : ℝ), 0 ≤ y → d.f (realPt (s.sign * y)) = w → ∀ y', y ≤ y' → d.f (realPt (s.sign * y')) ∈ C

/-- What joins the tip to a point of the line. -/
structure Way (d : ChordData) (C D : Set Sph) (w : Sph) : Prop where
  conn : IsPreconnected D
  sub : D ⊆ closure half
  img : ∀ p ∈ D, d.f p ∈ C
  tip : pt 0 ∈ D
  fin : ∃ p ∈ D, p ∉ half ∧ d.f p = w

theorem Way.exit {D : Set Sph} {w : Sph} (W : Way d C D w) (hg : d.f pole ∈ C) (hw : Out d C w) :
    ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ (∀ p ∈ D, d.f p ∈ C) ∧ pt 0 ∈ D ∧ pole ∈ D := by
  obtain ⟨p, hp, h1, h2⟩ := W.fin
  rcases bdry_cases (W.sub hp) h1 with rfl | ⟨s, y, hy, rfl⟩
  · exact ⟨D, W.conn, W.sub, W.img, W.tip, hp⟩
  · obtain ⟨R, r1, r2, r3, r4, r5⟩ := out_ray s y
    refine ⟨D ∪ R, W.conn.union _ hp r3 r1, union_subset W.sub r2, ?_, Or.inl W.tip, Or.inr r4⟩
    rintro p (h | h)
    · exact W.img p h
    · rcases r5 p h with rfl | ⟨y', hy', rfl⟩
      exacts [hg, hw s y hy h2 y' hy']

/-! ## The two pieces -/

variable (hd : d.good) (hC : IsClosed C) (tip : ∀ u ∈ closure half, d.f u = d.launch → u = pt 0) (hl : d.launch ∉ d.region)
  {T : ℝ} (hT : 0 < T) (qc : ContinuousOn q (Icc 0 T)) (q0 : q 0 = d.launch) (qr : MapsTo q (Ioo 0 T) d.region) (qC : MapsTo q (Icc 0 T) C)
include hd hC tip hl hT qc q0 qr qC

/-- The first piece. -/
theorem first_leg : IsPreconnected (pre d q (Ioo 0 T)) ∧ pre d q (Ioo 0 T) ⊆ closure half ∧ (∀ p ∈ pre d q (Ioo 0 T), d.f p ∈ C) ∧ pt 0 ∈ pre d q (Ioo 0 T) := by
  refine ⟨pre_conn hd isPreconnected_Ioo (qc.mono Ioo_subset_Icc_self) qr, pre_sub qr, pre_map hd qr hC fun t ht => qC (Ioo_subset_Icc_self ht), ?_⟩
  obtain ⟨p, hp, h1, -, h3⟩ := pre_end hd qr (b := 0) (by rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩) ((qc 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self) (q0 ▸ hl)
  exact tip p h1 (h3.trans q0) ▸ hp

/-- The way ends on the bank. -/
theorem way_one (hn : q T ∉ d.region) : Way d C (pre d q (Ioo 0 T)) (q T) := by
  obtain ⟨h1, h2, h3, h4⟩ := first_leg hd hC tip hl hT qc q0 qr qC
  obtain ⟨p, hp, -, k1, k2⟩ := pre_end hd qr (b := T) (by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩) ((qc T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self) hn
  exact ⟨h1, h2, h3, h4, p, hp, k1, k2⟩

/-- The way ends in the domain; from there a second piece leads to the bank. -/
theorem way_two (hn : q T ∈ d.region) {a b : ℝ} (hab : a ≤ b) (bc : ContinuousOn β (Icc a b)) (b0 : β a = q T) (h1 : β b ∉ d.region) (bC : MapsTo β (Icc a b) C) :
    ∃ e ∈ Icc a b, β e ∉ d.region ∧ ∃ D, Way d C D (β e) := by
  have hne : a < b := hab.lt_of_ne fun h => h1 (h ▸ b0 ▸ hn)
  obtain ⟨e, he, e1, e2, -⟩ := N11_4Avt.first_exit hne.le bc (region_open hd) (b0 ▸ hn) h1
  have hs : Ico a e ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans he.2⟩
  have br : MapsTo β (Ico a e) d.region := fun t ht => e2 t ht
  obtain ⟨k1, k2, k3, k4⟩ := first_leg hd hC tip hl hT qc q0 qr qC
  obtain ⟨p, hp, -, p1, p2⟩ := pre_end hd br (b := e) (by rw [closure_Ico he.1.ne]; exact ⟨he.1.le, le_rfl⟩) ((bc e ⟨he.1.le, he.2⟩).mono hs) e1
  -- the two preimages meet over the end of the first piece
  have m1 : InverseOn d.f half (q T) ∈ pre d q (Ioo 0 T) := by
    have c1 : ContinuousWithinAt (fun t => InverseOn d.f half (q t)) (Ioc 0 T) T :=
      ((inv_cont hd (q T) hn).comp ((qc T ⟨hT.le, le_rfl⟩).mono Ioc_subset_Icc_self) fun t ht => by
        rcases ht.2.lt_or_eq with h | rfl
        exacts [qr ⟨ht.1, h⟩, hn])
    have c2 := (c1.mono Ioo_subset_Ioc_self).mem_closure_image (by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩)
    refine closure_mono ?_ c2
    rintro _ ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have m2 : InverseOn d.f half (q T) ∈ pre d β (Ico a e) := b0 ▸ pre_mem ⟨le_rfl, he.1⟩
  refine ⟨e, ⟨he.1.le, he.2⟩, e1, _, k1.union _ m1 m2 (pre_conn hd isPreconnected_Ico (bc.mono hs) br), union_subset k2 (pre_sub br), ?_, Or.inl k4, p, Or.inr hp, p1, p2⟩
  rintro p (h | h)
  exacts [k3 p h, pre_map hd br hC (fun t ht => bC (hs ht)) p h]

end IGBlueprint.Lib.N11_4Tgi
