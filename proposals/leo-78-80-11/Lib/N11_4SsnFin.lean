import IGBlueprint.Lib.N11_4SsnLnk

/-! # Node 11.4, `SeenPart`: seen twins from posed chords

`Last`: the chord after a stroke or after nothing, with the path up to the end of the walk. `twn_rest`: two such chords which agree in a band are seen twins. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H : ℝ} {z z' w w' : Pt} {σ σ' c c' : Curve} {Z : Set Sph} {j : Fin 3} {g : ℂ → Sph}

/-- The chord `w.d` is that of `z` after the stroke `σ` (or nothing); up to pieces of the flank its path is `c`. -/
structure Last (Φ : Strand A) (H : ℝ) (z : Pt) (σ c : Curve) (w : Pt) : Prop where
  posed : Posed Φ (zone Φ z) w
  part : AfterPart z.d σ w.d
  x : w.x = z.x
  y : w.y = z.y
  sub : w.d.region ⊆ z.d.region
  on : σ.trace ⊆ w.P.trace
  path : ∀ Z, OffSame (wal Φ z.y) Z w.P c
  seat : ∀ j g, j ≠ 0 → Seat Φ H z j g → H < Φ.h (gEnd Φ j) → g '' rect ⊆ w.d.region

theorem region_ne (h : Posed Φ Z z) : z.d.region.Nonempty := h.chart.1.2.1.2.nonempty

theorem zone_univ (hi : z.μ ≠ .idle) : zone Φ z = univ := ite_eq_right hi

/-- **After a stroke.** -/
theorem last_stroke (hA : AfterStep) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hP : Posed Φ (zone Φ z) z) (hσ : Stroke Φ z σ) (hc : c.Simple)
    (hf : c = (way z.u z.m).join σ ∨ ∃ w : Curve, w.start = σ.finish ∧ w.trace ⊆ wal Φ z.y ∧ c = ((way z.u z.m).join σ).join w) : ∃ w, Last Φ H z σ c w := by
  have hl := linked h hi
  rw [zone_univ hi] at hP
  obtain ⟨d, a1, a2, a3, a4⟩ := hA A Φ z σ hP hl hσ
  have e1 : z.P.finish = σ.start := by rw [hσ.start, hP.tip]
  have e2 : (z.P.join σ).trace = z.P.trace ∪ σ.trace := N7_3Fin.trace_join e1
  refine ⟨tot z σ d, zone_univ (Φ := Φ) hi ▸ a2, a1, rfl, rfl, a4, ?_, fun Z => ?_, fun j g hj S hH => ?_⟩
  · rw [a3, e2]; exact subset_union_right
  · have hs := a2.simple
    rw [a3] at hs ⊢
    rw [hl.path] at hs ⊢
    rcases hf with rfl | ⟨w, w1, w2, rfl⟩
    · exact OffSame.rfl' _
    · have e3 : ((way z.u z.m).join σ).finish = w.start := (N1_1.join_finish _ _ (hl.path ▸ e1)).trans w1.symm
      refine OffSame.of_pre hs hc (prefix_refl _) (N10_9Fin.prefix_join e3) (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans ?_)
      rw [N7_3Fin.trace_join e3]
      exact union_subset_union_right _ w2
  · obtain ⟨p, hp, q, hq, b1, -⟩ := seat_rails S
    rw [bk₁, ite_eq_right hj] at b1
    refine mid_side a2 (seat_conn S) ?_ ?_ (seat_cl S hp) b1
    · rintro _ ⟨v, hv, rfl⟩
      have h1 := comp_sub hP.region (S.inside (mem_image_of_mem g hv))
      refine ⟨h1.1, fun h2 => ?_⟩
      rcases h2 with h2 | h2
      · exact h1.2 (Or.inl h2)
      · rw [a3, e2] at h2
        rcases h2 with h2 | h2
        · exact h1.2 (Or.inr h2)
        · exact disjoint_left.1 (S.off σ hσ) h2 (mem_image_of_mem g (rect_sub hv))
    · intro φ V L hV
      refine S.inside.trans (comp_max L.comp (comp_conn hP.region) (fun v hv => ?_) ?_)
      · have h1 := hP.off_cut hv
        refine ⟨h1.1, fun h2 => h1.2 (Or.inl ?_)⟩
        rcases h2 with h2 | h2
        · exact Or.inl (wal_eq (Φ := Φ) z.x z.y ▸ h2)
        · exact Or.inr h2
      · obtain ⟨v, hv⟩ := region_ne a2
        exact ⟨v, a4 hv, hV hv⟩

/-- **No stroke.** -/
theorem last_still (hP : Posed Φ (zone Φ z) z) (hc : ∀ Z, OffSame (wal Φ z.y) Z z.P c) : Last Φ H z (Curve.const z.d.launch) c z where
  posed := hP
  part := Or.inl rfl
  x := rfl
  y := rfl
  sub := Subset.rfl
  on := by
    rw [DefectA06.trace_const, singleton_subset_iff, hP.tip]
    exact ⟨1, N11_3Fin.I1, rfl⟩
  path := hc
  seat _ _ _ S _ := S.inside

theorem OffSame.congr {W W' : Set Sph} (h : OffSame W Z c c') (hW : W ∩ Z = W' ∩ Z) : OffSame W' Z c c' := by
  have key : ∀ c : Curve, (c.trace \ W) ∩ Z = (c.trace \ W') ∩ Z := fun c => by
    ext p
    have := Set.ext_iff.1 hW p
    simp only [mem_inter_iff, Set.mem_sdiff] at this ⊢
    tauto
  exact ⟨by rw [← key, ← key]; exact h.set, fun p hp q hq => h.order p (key c ▸ hp) q (key c ▸ hq)⟩

/-- The cuts of two states which agree are the same in the window. -/
theorem cut_eq (Al : Alike Φ Z w w') : (wal Φ w.y ∪ w.x.trace ∪ w.P.trace) ∩ Z = (wal Φ w'.y ∪ w'.x.trace ∪ w'.P.trace) ∩ Z := by
  ext p
  have h1 := Set.ext_iff.1 Al.wall p
  have h2 := Set.ext_iff.1 Al.path.set p
  rw [Al.mid]
  simp only [mem_inter_iff, mem_union, Set.mem_sdiff] at h1 h2 ⊢
  tauto

theorem comp_flks (hw : Posed Φ Z w) : IsComp (half \ (wal Φ w.y ∪ w.x.trace ∪ w.P.trace)) w.d.region := flks (Φ := Φ) w.x w.y ▸ hw.region

theorem seen_same (P : Posed Φ Z w) (P' : Posed Φ Z w') (Al : Alike Φ Z w w') {q : Sph} {r : ℝ} (hZ : band (level q) r ⊆ Z) (hc : q ∈ w.d.region)
    (hc' : q ∈ w'.d.region) : seenOf w.d.region q r = seenOf w'.d.region q r := by
  refine seen_eq (comp_flks P) (comp_flks P') hc hc' ?_
  have := cut_eq Al
  ext p
  have h1 := Set.ext_iff.1 this p
  simp only [mem_inter_iff] at h1 ⊢
  exact ⟨fun h => ⟨(h1.1 ⟨h.1, hZ h.2⟩).1, h.2⟩, fun h => ⟨(h1.2 ⟨h.1, hZ h.2⟩).1, h.2⟩⟩

/-- **Seen twins, without strokes in sight.** -/
theorem twn_rest (hR : RimStep) (P : Posed Φ Z w) (P' : Posed Φ Z w') (Al : Alike Φ Z w w') {q : Sph} {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hZ : band (level q) r' ⊆ Z) (hc : q ∈ w.d.region) (hc' : q ∈ w'.d.region) (q0 : q ≠ pt 0) (q1 : q ≠ pole)
    (hs : (Sees w.d (seenOf w.d.region q r') q r' w.x.openTrace ∧ Sees w.d (seenOf w.d.region q r') q r' w.x.openTraceᶜ) ∨
      (w.P = w'.P ∧ Sees w.d (seenOf w.d.region q r') q r' (wal Φ w.y \ w.P.trace) ∧ Sees w.d (seenOf w.d.region q r') q r' w.P.trace))
    (h : AfterPart z.d σ w.d) (h' : AfterPart z'.d σ' w'.d) (hσ : σ.trace ⊆ w.P.trace) (hσ' : σ'.trace ⊆ w'.P.trace) : Twn Φ.k q r z.d σ z'.d σ' := by
  obtain ⟨a1, a2, -⟩ := hR A Φ Z w w' q r' P P' Al (hr.trans_le hrr) hZ hc hc' (seen_same P P' Al hZ hc hc') hs
  have hb : band (level q) r ⊆ Z := fun p hp => hZ (mem_band.2 ⟨(mem_band.1 hp).1, (mem_band.1 hp).2.1, (mem_band.1 hp).2.2.trans hrr⟩)
  have e := seen_same P P' Al hb hc hc'
  have off : ∀ {w : Pt}, Posed Φ Z w → Disjoint w.d.region w.P.trace := fun hw => disjoint_left.2 fun p h1 h2 => (hw.off_cut h1).2 (Or.inr h2)
  refine Twn.rest w.d w'.d h h' (self_seen hc q0 q1 hr) e ?_ ?_ (rim_sub a1 a2 (seen_mono Subset.rfl hrr) hrr)
  · exact (off P).mono ((seen_sub _ _ _).trans inter_subset_left) hσ
  · rw [e]; exact (off P').mono ((seen_sub _ _ _).trans inter_subset_left) hσ'

/-- The bank on the side of the flank is off the domain and off the middle. -/
theorem bank_off (h : Ready Φ N₀ B₀ z) (hP : Posed Φ (zone Φ z) z) {q : Sph} (hq : q ∈ bk₂ Φ j z) : q ∉ z.d.region ∧ q ∉ z.x.openTrace := by
  have key : q ∈ wal Φ z.y ∨ q ∈ z.P.trace := by
    unfold bk₂ at hq
    split_ifs at hq with h1 h2
    · exact Or.inl hq.1
    · refine Or.inr ?_
      have hi : z.μ ≠ .idle := fun hi => (h.idle hi).1 h2
      rw [(linked h hi).path]
      exact (front_link h.way.front).2 hq
    · exact Or.inr hq.1
  refine ⟨fun h1 => (hP.off_cut h1).2 ?_, fun h1 => ?_⟩
  · exact key.elim (fun h2 => Or.inl (Or.inl h2)) Or.inr
  · exact key.elim (fun h2 => disjoint_left.1 hP.apart h2 h1) fun h2 => disjoint_left.1 hP.off h2 h1

/-- **Seen twins at the gates `1`, `2`.** -/
theorem twn_last (hR : RimStep) (h : Ready Φ N₀ B₀ z) (hP : Posed Φ (zone Φ z) z) (K : Last Φ H z σ c w) (K' : Last Φ H z' σ' c' w') (hx : z.x = z'.x)
    (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z) (hcc : OffSame (wal Φ z.y) Z c c') (hZ : Z ⊆ zone Φ z) (hZ' : Z ⊆ zone Φ z') (hj : j ≠ 0)
    (S : Seat Φ H z j g) (S' : Seat Φ H z' j g) (hH : H < Φ.h (gEnd Φ j)) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hr' : 2 * H < r')
    (hb : band (level (g rCenter)) r' ⊆ Z) : Twn Φ.k (g rCenter) r z.d σ z'.d σ' := by
  have hw' : wal Φ w.y ∩ Z = wal Φ w'.y ∩ Z := by rw [K.y, K'.y]; exact hw
  have Al : Alike Φ Z w w' := by
    refine ⟨K.x.trans (hx.trans K'.x.symm), hw', ?_⟩
    rw [K.y]
    exact ((K.path Z).trans hcc).trans ((K'.path Z).congr hw.symm).symm
  have G := K.seat j g hj S hH
  have hc := mem_image_of_mem g center_mem
  obtain ⟨p, hp, q, hq, b1, b2⟩ := seat_rails S
  rw [bk₁, ite_eq_right hj] at b1
  obtain ⟨b3, b4⟩ := bank_off h hP b2
  have b5 : g p ∉ z.d.region := fun h1 => (hP.off_cut h1).2 (Or.inl (Or.inr (open_sub _ b1)))
  have n := seat_ne S hH (rect_sub center_mem)
  refine twn_rest hR (K.posed.mono hZ) (K'.posed.mono hZ') Al hr hrr hb (G hc) (K'.seat j g hj S' hH hc) n.1 n.2 (Or.inl ⟨?_, ?_⟩) K.part K'.part K.on K'.on
  · exact seat_sees S hH K.posed G hr' hp (K.x ▸ b1) fun h1 => b5 (K.sub h1)
  · exact seat_sees S hH K.posed G hr' hq (show g q ∉ w.x.openTrace from K.x ▸ b4) fun h1 => b3 (K.sub h1)

/-- The whole path after a stroke and the way along the flank. -/
theorem follow_way {m : Curve} (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hσ : Stroke Φ z σ) (hf : Follow Φ z σ m) :
    way z.u m = (way z.u z.m).join σ ∨ ∃ w : Curve, w.start = σ.finish ∧ w.trace ⊆ wal Φ z.y ∧ way z.u m = ((way z.u z.m).join σ).join w := by
  have e1 : z.m.finish = σ.start := (linked h hi).last.trans hσ.start.symm
  have e2 := (way_links h).2
  have e3 : (way z.u (z.m.join σ)) = (way z.u z.m).join σ := (N8_2Arc.tail_join_assoc e2 e1).symm
  rcases hf with ⟨-, e⟩ | ⟨w, w1, ⟨w2, -⟩, -, e⟩
  · left; rw [e, e3]
  · refine Or.inr ⟨w, w1, w2, ?_⟩
    rw [e, ← e3]
    exact (N8_2Arc.tail_join_assoc (e2.trans (N8_2Arc.tail_join_start e1).symm) ((N1_1.join_finish _ _ e1).trans w1.symm)).symm

/-- **`Carried`.** -/
theorem carried_of (hA : AfterStep) (hR : RimStep) (hP : ∀ z, Ready Φ N₀ B₀ z → Posed Φ (zone Φ z) z) (hH : ∀ e, H < Φ.h e) : Carried Φ N₀ B₀ H := by
  intro z z' σ h h' hi hi' hx hy hu hσ hf j hj g S S' r hr
  have i' : z'.μ ≠ .idle := by rw [hi']; decide
  obtain ⟨w, K⟩ := last_stroke (H := H) hA h hi (hP z h) hσ h'.way.simple (hu ▸ follow_way h hi hσ hf)
  have K' : Last Φ H z' (Curve.const z'.d.launch) (way z'.u z'.m) z' := last_still (hP z' h') fun Z => by
    rw [(linked h' i').path]; exact OffSame.rfl' _
  exact twn_last (Z := univ) (r' := max r (2 * H + 1)) hR h (hP z h) K K' hx (by rw [hy]) (OffSame.rfl' _) (zone_univ hi).symm.subset
    (zone_univ i').symm.subset hj S S' (hH _) hr (le_max_left _ _) ((lt_add_one _).trans_le (le_max_right _ _)) (subset_univ _)

end IGBlueprint.Lib.N11_4Ssn
