import IGBlueprint.Lib.N11_4SscTxt
import IGBlueprint.Lib.N11_4SscMat
import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N47_2FinPieFin
import IGBlueprint.Lib.N80_1ZOrd
import IGBlueprint.Lib.N11_4ShkDed
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N11_4CardMCut

/-! # Node 11.4, `PocketStep`: from one walk to two

`Pin`: after the first stroke, what is seen from the gate `0` touches the whole path only in the path so far and in the stroke. `PinStep`: this holds for every
walk which is drawn. `pocketStepW_of`: **`PinStep` gives `PocketStepW`**; the seen parts of two walks which match in the window are the same, and the strokes match
on their closure. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Rmt IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_3Fin (run_cont I0 I1)
open Strand (Based)

variable {A : Scheme}

/-- What is seen from the gate after the first stroke touches the whole path only in the path so far and in the stroke. -/
def Pin (z : Pt) (σ m : Curve) (c : Sph) (r : ℝ) : Prop :=
  closure (seenOf (z.d.region \ σ.trace) c r) ∩ (way z.u m).trace ⊆ z.P.trace ∪ σ.trace

/-- **`Pin` for every walk which is drawn.** -/
def PinStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ z m, Ready Φ N₀ B₀ z → Over Φ z.y z.u m → Ended Φ N₀ B₀ z m → z.μ = .fresh →
        ∀ σ, Stroke Φ z σ → (z.m.join σ).Prefix m → ∀ g, Seat Φ H z 0 g → ∀ r : ℝ, 0 < r → Pin z σ m (g rCenter) r

/-! ### Paths -/

section paths
variable {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {σ m : Curve}

theorem start_eq (h : Ready Φ N₀ B₀ z) (hp : (z.m.join σ).Prefix m) (hs : Stroke Φ z σ) (hi : z.μ ≠ .idle) : m.start = z.u.1.finish := by
  rw [← prefix_start hp, N42_1Fin.start_join (join_ok h hi hs), h.link]

/-- The path up to the end of the stroke, as a first part of the whole path. -/
theorem way_pre (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hp : (z.m.join σ).Prefix m) :
    way z.u (z.m.join σ) = z.P.join σ ∧ (z.P.join σ).Prefix (way z.u m) := by
  have e1 : z.m.finish = σ.start := join_ok h hi hs
  have e2 := (way_links h).2
  have e3 : way z.u (z.m.join σ) = (way z.u z.m).join σ := (N8_2Arc.tail_join_assoc e2 e1).symm
  rw [(linked h hi).path]
  refine ⟨e3, e3 ▸ QSep80.join_prefix_mono ?_ hp⟩
  rw [start_eq h hp hs hi]
  exact (N1_1.join_finish _ _ (front_link h.way.front).1)

theorem stroke_sub (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hp : (z.m.join σ).Prefix m) :
    z.P.trace ∪ σ.trace ⊆ (way z.u m).trace := by
  obtain ⟨-, h2⟩ := way_pre h hi hs hp
  have e : z.P.finish = σ.start := by rw [hs.start, (linked h hi).path]; exact (way_finish h).trans (linked h hi).last
  rw [← N7_3Fin.trace_join e]
  exact prefix_sub h2

end paths

/-! ### One inclusion -/

section one
variable {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt} {σ σ' m m' : Curve} {Z : Set Sph} {c : Sph} {r : ℝ}

theorem seen_in (hP : Posed Φ univ z) (h' : Ready Φ N₀ B₀ z') (hx : z.x = z'.x) (hPP : z.P = z'.P) (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z)
    (hM : (way z.u m).trace ∩ Z = (way z'.u m').trace ∩ Z) (hσ' : σ'.trace ⊆ (way z'.u m').trace) (pin : Pin z σ m c r) (hb : band (level c) r ⊆ Z)
    (hc' : c ∈ z'.d.region) : seenOf (z.d.region \ σ.trace) c r ⊆ seenOf (z'.d.region \ σ'.trace) c r := by
  set O := seenOf (z.d.region \ σ.trace) c r with hO
  by_cases hF : c ∈ (z.d.region \ σ.trace) ∩ band (level c) r
  swap
  · rw [hO, seenOf, connectedComponentIn_eq_empty hF]; exact empty_subset _
  have cO : c ∈ O := mem_connectedComponentIn hF
  have pre : IsPreconnected O := isPreconnected_connectedComponentIn
  have sub : ∀ {q}, q ∈ O → q ∈ (z.d.region \ σ.trace) ∩ band (level c) r := fun hq => seen_sub _ _ _ hq
  have cut : ∀ {q}, q ∈ O → q ∈ half \ (wal Φ z.y ∪ z.x.trace ∪ z.P.trace) := fun hq => hP.off_cut (sub hq).1.1
  refine seen_of pre cO (fun q hq => ⟨?_, fun h1 => ?_⟩) fun q hq => (sub hq).2
  · refine comp_max h'.region pre (fun v hv => ⟨(cut hv).1, fun h1 => ?_⟩) ⟨c, cO, hc'⟩ hq
    rw [flks] at h1
    rcases h1 with (h1 | h1) | h1
    · exact (cut hv).2 (Or.inl (Or.inl (hw.symm.subset ⟨h1, hb (sub hv).2⟩).1))
    · exact (cut hv).2 (Or.inl (Or.inr (hx ▸ h1)))
    · exact (cut hv).2 (Or.inr (hPP ▸ h1))
  · have h2 : q ∈ (way z.u m).trace := (hM.symm.subset ⟨hσ' h1, hb (sub hq).2⟩).1
    rcases pin ⟨subset_closure hq, h2⟩ with h3 | h3
    · exact (cut hq).2 (Or.inr h3)
    · exact (sub hq).1.2 h3

end one

/-! ### Two walks -/

section two
variable {Φ : Strand A} {N₀ : ℕ} {B₀ H : ℝ} {z z' : Pt} {σ σ' m m' : Curve} {Z : Set Sph} {g : ℂ → Sph} {r : ℝ}

theorem band_closed (ℓ r : ℝ) : IsClosed (band ℓ r) := by
  have : band ℓ r = {p | high (ℓ + r) p}ᶜ ∩ {p | low (ℓ - r) p}ᶜ := rfl
  rw [this]
  exact (N14_1.isOpen_high _).isClosed_compl.inter (N14_1.isOpen_low _).isClosed_compl

/-- The stroke as a piece of the whole path. -/
theorem piece (h : Ready Φ N₀ B₀ z) (hP : Posed Φ univ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hp : (z.m.join σ).Prefix m) :
    ∃ q₁ q₂ : ℝ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ q₂ ≤ 1 ∧ (way z.u m).part q₁ q₂ = σ ∧ (way z.u m).run q₁ = σ.start ∧ (way z.u m).run q₂ = σ.finish ∧
      σ.trace = (way z.u m).run '' Icc q₁ q₂ := by
  obtain ⟨-, h2⟩ := way_pre h hi hs hp
  have e : z.P.finish = σ.start := by rw [hs.start, hP.tip]
  have nt : z.P.Nontrivial := by
    refine ⟨z.P.start, N7_3Fin.start_mem _, z.P.finish, N7_3Fin.finish_mem _, fun h0 => ?_⟩
    exact absurd (hP.simple I0 I1 h0) (by norm_num)
  obtain ⟨q₁, q₂, a1, a2, a3, a4, -⟩ := N47_2Fin.Pie.prefix_split h2 e nt
  have cr := N11_3Fin.run_cont (way z.u m)
  have ends := N11_3Fin.seg_ends cr ⟨a1, a2.trans a3⟩ ⟨a1.trans a2, a3⟩
  have tr := N11_3Fin.seg_trace cr ⟨a1, a2.trans a3⟩ ⟨a1.trans a2, a3⟩
  rw [← part_run, a4] at ends tr
  have lt : q₁ < q₂ := lt_of_le_of_ne a2 fun e' => by
    rw [e'] at ends
    exact absurd (hs.simple I0 I1 (ends.1.trans ends.2.symm)) (by norm_num)
  exact ⟨q₁, q₂, a1, lt, a3, a4, ends.1.symm, ends.2.symm, by rw [tr, uIcc_of_le a2]⟩

/-- Where the two flanks agree on an open set, they have the same dead points there. -/
theorem ded_win {Z : Set Sph} (hZ : IsOpen Z) {y y' : Curve} (hw : wal Φ y ∩ Z = wal Φ y' ∩ Z) {q : Sph} (hq : q ∈ Z) (h : q ∈ ded Φ y) :
    q ∈ ded Φ y' := by
  cases hi : Φ.i
  · by_cases h0 : ‖value q‖ = 0
    · exact N11_4Shk.ded_end hi h0
    have h' := h
    simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq] at h' ⊢
    intro hc
    rcases N11_4Shk.ray_cases hc with rfl | rfl | ⟨x, hx, rfl⟩
    · exact absurd (by show ‖(0:ℂ)‖ = 0; simp) h0
    · exact absurd (by show ‖(0:ℂ)‖ = 0; simp) h0
    rw [N11_4Shk.ray_norm hx] at h' ⊢
    have hz : ∀ᶠ r in 𝓝[<] x, realPt (Φ.s.sign * r) ∈ Z := by
      apply nhdsWithin_le_nhds
      have hc' : Continuous fun r : ℝ => realPt (Φ.s.sign * r) := N8_1Fin.continuous_realPt.comp (continuous_const.mul continuous_id)
      exact hc'.continuousAt.preimage_mem_nhds (hZ.mem_nhds hq)
    filter_upwards [h' hc, hz] with r h1 h2 h3 using h1 (hw.symm.subset ⟨h3, h2⟩).1
  · simpa only [ded, hi, ite_true, mem_ofPred_eq] using h

/-- The end of a stroke in the closure of the seen part is that of the other stroke. -/
theorem same_end (hZo : IsOpen Z) (hs : Stroke Φ z σ) (hs' : Stroke Φ z' σ') (e0 : σ.start = σ'.start) (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z) (hZ : σ.finish ∈ Z)
    (h1 : σ.finish ∈ σ'.trace) : σ.finish = σ'.finish := by
  rcases hs.stop with ⟨-, h2, -⟩ | ⟨h2, h3, -⟩
  · exact hs'.first ⟨h1, Or.inl h2⟩
  · refine hs'.first ⟨h1, Or.inr ⟨(hw.subset ⟨h2, hZ⟩).1, ded_win hZo hw hZ h3, fun h4 => ?_⟩⟩
    exact absurd (hs.simple I0 I1 ((mem_singleton_iff.1 h4).trans e0.symm).symm) (by norm_num)

/-- The strokes have the same points in the closure of the seen part. -/
theorem meet_cl {O : Set Sph} (CZ : closure O ⊆ Z) (hs : Stroke Φ z σ) (l0 : σ.start = σ'.start) (sub : σ.trace ⊆ (way z.u m).trace)
    (hM : (way z.u m).trace ∩ Z = (way z'.u m').trace ∩ Z) (pin : closure O ∩ (way z'.u m').trace ⊆ z.P.trace ∪ σ'.trace) :
    σ.trace ∩ closure O ⊆ σ'.trace := by
  rintro q ⟨h1, h2⟩
  rcases pin ⟨h2, (hM.subset ⟨sub h1, CZ h2⟩).1⟩ with h3 | h3
  · rw [hs.meet ⟨h1, h3⟩, l0]; exact N7_3Fin.start_mem _
  · exact h3

/-- The match on the closure of the seen part. -/
theorem match_two {O : Set Sph} (hZo : IsOpen Z) (CZ : closure O ⊆ Z) (h : Ready Φ N₀ B₀ z) (h' : Ready Φ N₀ B₀ z') (hP : Posed Φ univ z)
    (hP' : Posed Φ univ z') (ms : (way z.u m).Simple) (ms' : (way z'.u m').Simple) (hi : z.μ ≠ .idle) (hi' : z'.μ ≠ .idle)
    (hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z) (hW : OrderedMatch Z (way z.u m) (way z'.u m')) (hs : Stroke Φ z σ) (hs' : Stroke Φ z' σ')
    (hp : (z.m.join σ).Prefix m) (hp' : (z'.m.join σ').Prefix m') (l0 : σ.start = σ'.start)
    (m1 : σ.trace ∩ closure O ⊆ σ'.trace) (m2 : σ'.trace ∩ closure O ⊆ σ.trace) : OrderedMatch (closure O) σ σ' := by
  have ee : σ.trace ∩ closure O = σ'.trace ∩ closure O := Subset.antisymm (fun q hq => ⟨m1 hq, hq.2⟩) fun q hq => ⟨m2 hq, hq.2⟩
  obtain ⟨q₁, q₂, a1, a2, a3, a4, a5, a6, a7⟩ := piece h hP hi hs hp
  obtain ⟨p₁, p₂, b1, b2, b3, b4, b5, b6, b7⟩ := piece h' hP' hi' hs' hp'
  have hMt : Mat (closure O) (way z.u m) (way z'.u m') q₁ q₂ p₁ p₂ := by
    refine mat_piece ms ms' isClosed_closure CZ (mat_of_ordered hW) a1 a2 a3 b1 b2 b3 (by rw [← a7, ← b7]; exact ee) (fun _ => by rw [a5, b5, l0])
      fun h1 => ?_
    rw [a6, b6]
    rcases h1 with h1 | h1
    · rw [a6] at h1
      exact same_end hZo hs hs' l0 hw (CZ h1) (m1 ⟨N7_3Fin.finish_mem _, h1⟩)
    · rw [b6] at h1
      exact (same_end hZo hs' hs l0.symm hw.symm (CZ h1) (m2 ⟨N7_3Fin.finish_mem _, h1⟩)).symm
  obtain ⟨α, hα, α0, α1⟩ := N11_4.along_part ms ⟨a1, a2.le.trans a3⟩ ⟨a1.trans a2.le, a3⟩ a2
  obtain ⟨β, hβ, β0, β1⟩ := N11_4.along_part ms' ⟨b1, b2.le.trans b3⟩ ⟨b1.trans b2.le, b3⟩ b2
  rw [a4] at hα
  rw [b4] at hβ
  have n1 := mat_along (Z := closure O) hα I0
  have n2 := mat_along (Z := closure O) hβ I0
  rw [α0, α1] at n1
  rw [β0, β1] at n2
  exact (mat_trans (mat_trans n1 hMt) (mat_symm n2)).ordered

theorem pocket_two (hZo : IsOpen Z) (h : Ready Φ N₀ B₀ z) (h' : Ready Φ N₀ B₀ z') (hP : Posed Φ univ z) (hP' : Posed Φ univ z') (o : Over Φ z.y z.u m)
    (o' : Over Φ z'.y z'.u m') (hu : z.u = z'.u) (hx : z.x = z'.x) (f : z.μ = .fresh) (f' : z'.μ = .fresh)
    (hF : OrderedMatch Z (flk Φ z.x z.y Φ.s) (flk Φ z'.x z'.y Φ.s)) (hW : OrderedMatch Z (way z.u m) (way z'.u m')) (hs : Stroke Φ z σ) (hs' : Stroke Φ z' σ')
    (hp : (z.m.join σ).Prefix m) (hp' : (z'.m.join σ').Prefix m') (S : Seat Φ H z 0 g) (S' : Seat Φ H z' 0 g) (hb : band (level (g rCenter)) r ⊆ Z)
    (pin : Pin z σ m (g rCenter) r) (pin' : Pin z' σ' m' (g rCenter) r) :
    seenOf (z.d.region \ σ.trace) (g rCenter) r = seenOf (z'.d.region \ σ'.trace) (g rCenter) r ∧
      OrderedMatch (closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)) σ σ' := by
  have hi : z.μ ≠ .idle := by simp [f]
  have hi' : z'.μ ≠ .idle := by simp [f']
  have hw : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z := by rw [wal_eq z.x, wal_eq z'.x]; exact match_set hF
  have hM := match_set hW
  obtain ⟨-, e⟩ := zero_alike h h' f f' hu hx hw
  have sub := stroke_sub h hi hs hp
  have sub' := stroke_sub h' hi' hs' hp'
  have k1 := seen_in hP h' hx e hw hM (subset_union_right.trans sub') pin hb (S'.inside (mem_image_of_mem g center_mem))
  have k2 := seen_in hP' h hx.symm e.symm hw.symm hM.symm (subset_union_right.trans sub) pin' hb (S.inside (mem_image_of_mem g center_mem))
  have eq := Subset.antisymm k1 k2
  refine ⟨eq, ?_⟩
  have CZ : closure (seenOf (z.d.region \ σ.trace) (g rCenter) r) ⊆ Z :=
    (closure_minimal ((seen_sub _ _ _).trans inter_subset_right) (band_closed _ _)).trans hb
  have l0 : σ.start = σ'.start := by
    rw [hs.start, hs'.start, (h.fresh f).2.2, (h'.fresh f').2.2, hu]
  have q1 : closure (seenOf (z.d.region \ σ.trace) (g rCenter) r) ∩ (way z'.u m').trace ⊆ z.P.trace ∪ σ'.trace := by
    rw [eq, e]; exact pin'
  have q2 : closure (seenOf (z.d.region \ σ.trace) (g rCenter) r) ∩ (way z.u m).trace ⊆ z'.P.trace ∪ σ.trace := by
    rw [← e]; exact pin
  exact match_two hZo CZ h h' hP hP' o.1 o'.1 hi hi' hw hW hs hs' hp hp' l0 (meet_cl CZ hs l0 (subset_union_right.trans sub) hM q1)
    (meet_cl CZ hs' l0.symm (subset_union_right.trans sub') hM.symm q2)

end two

/-- **`PinStep` gives `PocketStepW`.** -/
theorem pocketStepW_of {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) {i : Bool} {k : ℝ} {p : Profile}
    (hK : PinStep Adm i k p) : PocketStepW Adm i k p := by
  filter_upwards [hK] with L hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  obtain ⟨D1, q1⟩ := hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  refine ⟨max D1 (max (80 * L) (H + 1)), ?_⟩
  intro C D D₀ D₁ Φ hΦ z z' m m' h h' o o' en en' sm sm' hu hx f f' R hR hc hF hW σ σ' hs hs' hp hp' g S S' r hr hb
  have o1 := ok_mono hΦ (le_max_left _ _)
  have o2 : 80 * L ≤ max D1 (max (80 * L) (H + 1)) := (le_max_left _ _).trans (le_max_right _ _)
  have G := N11_4Sdc.geo_of (Φ := Φ) (hv p L A hA) h₀ h₁ o2 hΦ
  have pz : ∀ {w : Pt}, Ready Φ N₀ B₀ w → w.μ = .fresh → Posed Φ univ w := fun {w} hw fw => by
    have := N11_4Ssa.posed G h₀ hw
    rwa [zone_univ (by rw [fw]; decide)] at this
  exact pocket_two (N10_9Fin.isOpen_near _ _) h h' (pz h f) (pz h' f') o o' hu hx f f' hF hW hs hs' hp hp' S S' hb (q1 C D D₀ D₁ o1 z m h o en f σ hs hp g S r hr)
    (q1 C D D₀ D₁ o1 z' m' h' o' en' f' σ' hs' hp' g S' r hr)

end IGBlueprint.Lib.N11_4Ssn
