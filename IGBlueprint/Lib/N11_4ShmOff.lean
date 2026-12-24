import IGBlueprint.Lib.N11_4ShmWin
import IGBlueprint.Lib.N11_4ArvSlt

/-! # Node 11.4, `KeepStep`: the path keeps off the core of the other end

A walk of `Mid` which has been in the core of the other end does not leave the window of this end again before it comes to its gate. `off_box`: at a boxed end by the
return condition of the central arcs. `off_flat`: along the wall, since the last part of the arc is a simple path in a ray. `off_twin`: where the walk repeats the first
walk, since a fair walk does not run along the flank where the wall is positive. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdm (wnd core)
open IGBlueprint.Lib.N11_4Sch (fp leg leg_facts Stop)
open IGBlueprint.Lib.N11_4Shb (Spot)
open IGBlueprint.Lib.N11_4Sdj (Geo Before act_box act_flat act_twin V_flat V_twin fst₁ all_times first_before first_test read_chord firstTest_iff)
open IGBlueprint.Lib.N12_2Fin (bp near_iff ray_unique level_near)
open IGBlueprint.Lib.N11_4Sdp (Lane eta)
open IGBlueprint.Lib.N9_3Fin (Rim)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y c m : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {n : ℕ} {B : ℝ} {r₁ : ℝ}

/-! ### Times -/

/-- The times of the reversed curve. -/
theorem rev_times {C : Curve} (hC : C.Simple) {s τ : ℝ} (hs : s ∈ I) (hτ : τ ∈ I) (h : s ≤ τ) :
    ∃ α β, α ∈ I ∧ β ∈ I ∧ α ≤ β ∧ C.rev.run α = C.run τ ∧ C.rev.run β = C.run s := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := N72_7Fin.Asi.rev_run hC
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have k : ∀ u ∈ I, κ (1 - u) ∈ I ∧ C.rev.run (κ (1 - u)) = C.run u := fun u hu => by
    have hu' : 1 - u ∈ I := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨⟨h2.symm.le.trans (h1.monotoneOn I0 hu' hu'.1), (h1.monotoneOn hu' I1 hu'.2).trans h3.le⟩, by rw [h4 _ hu', sub_sub_cancel]⟩
  refine ⟨κ (1 - τ), κ (1 - s), (k τ hτ).1, (k s hs).1, ?_, (k τ hτ).2, (k s hs).2⟩
  exact h1.monotoneOn ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)

/-- A connected part of an arc holds what is between two of its points. -/
theorem conn_btw {R : Curve} (hR : R.Simple) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ R.trace) {s₁ s₂ t : ℝ} (h1I : s₁ ∈ I) (h2I : s₂ ∈ I) (h1 : R.run s₁ ∈ S)
    (h2 : R.run s₂ ∈ S) (h1t : s₁ ≤ t) (ht2 : t ≤ s₂) : R.run t ∈ S := by
  have cr := (N17_2Window.continuous_run R)
  have tI : t ∈ I := ⟨h1I.1.trans h1t, ht2.trans h2I.2⟩
  have c1 : IsClosed (R.run '' Icc 0 t) := (isCompact_Icc.image cr).isClosed
  have c2 : IsClosed (R.run '' Icc t 1) := (isCompact_Icc.image cr).isClosed
  obtain ⟨p, hp, ⟨u, hu, e⟩, v, hv, e'⟩ := (isPreconnected_closed_iff.1 hS) _ _ c1 c2 (fun q hq => by
    obtain ⟨r, hr, rfl⟩ := hs hq
    rcases le_total r t with h | h
    · exact Or.inl ⟨r, ⟨hr.1, h⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨h, hr.2⟩, rfl⟩) ⟨_, h1, s₁, ⟨h1I.1, h1t⟩, rfl⟩ ⟨_, h2, s₂, ⟨ht2, h2I.2⟩, rfl⟩
  have h : u = v := hR ⟨hu.1, hu.2.trans tI.2⟩ ⟨tI.1.trans hv.1, hv.2⟩ (e.trans e'.symm)
  have : t = u := le_antisymm (h ▸ hv.1) hu.2
  rw [this, e]; exact hp

/-- The clock of the flank. -/
theorem flank_clock (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) {r : ℝ} (hr : 0 < r) :
    ∃ τ ∈ I, (flank Φ y).run τ = fp (sd Φ) φ r ∧ ∀ v, 0 ≤ v → v ≤ r → ∃ σ ∈ Icc 0 τ, (flank Φ y).run σ = fp (sd Φ) φ v := by
  have cl : (alongRay (sd Φ)).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _
  have h1 : (linePiece 0 ((sd Φ).sign * r)).Prefix (alongRay (sd Φ)) := N47_3Fin.line_pre (by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr)
  have h2 := N60_4Fin.prefix_map h1 (K.chart.2.mono cl)
  rw [show (alongRay (sd Φ)).map φ = flank Φ y from K.wall] at h2
  obtain ⟨τ, hτ, e⟩ := h2
  have e : (flank Φ y).part 0 τ = leg (sd Φ) φ 0 r := by unfold leg; rw [mul_zero]; exact e
  obtain ⟨-, l2, l3⟩ := leg_facts (sd Φ) K.chart.2 0 r
  refine ⟨τ, hτ, by rw [← l2, ← e, N1_1J.part_finish], fun v h0 hv => ?_⟩
  have h3 : fp (sd Φ) φ v ∈ ((flank Φ y).part 0 τ).trace := by rw [e, l3 hr.le]; exact ⟨v, ⟨h0, hv⟩, rfl⟩
  rw [N15_1.trace_part _ le_rfl hτ.1 hτ.2] at h3
  exact h3

/-! ### The three kinds of ends -/

/-- At a boxed end. -/
theorem off_box (S : N11_4Sch.Site Φ Dm) (hb : Boxed Φ.i Φ.b Φ.u) (M : Φ.Mid y c) (hm : m.Prefix (Φ.arc c)) (hf : m.finish ∉ wnd Φ Φ.b) :
    Disjoint m.trace (core Φ Φ.b) := by
  have L0 := S.geo.pos
  have hw : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [S.base₁.at_, S.base₁.prof]; exact (act_box hb).2
  obtain ⟨⟨t, ht, hK, -, h3⟩, -⟩ := M.boxed₁ hb
  have st := ((S.base₁.ok.central.edgeCompact Φ.J₁.h Φ.s hw).2 _ hK).2.2.2.1
  rw [S.base₁.at_, S.base₁.len] at st
  have sQ : (Φ.arc c).rev.Simple := N14_1.simple_rev M.simple
  have cz := N11_4Rdn.zm_cont Φ.b (Φ.h Φ.b)
  obtain ⟨κ, hκ, hrun⟩ := N62_7Fin.map_clock sQ (F := N11_4Rdn.zm Φ.b (Φ.h Φ.b)) cz.continuousOn
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev).run (κ u) = N11_4Rdn.zm Φ.b (Φ.h Φ.b) ((Φ.arc c).rev.run u) := hrun
  have zn : ∀ (q : Sph) (l : ℝ), N11_4Rdn.zm Φ.b (Φ.h Φ.b) q ∈ Φ.b.near (-l) ↔ q ∈ Φ.b.near (Φ.h Φ.b - l) := fun q l => by
    rw [sub_eq_add_neg, add_comm]; exact (N11_4.zoom_mem_near _ _ _ _).trans (by rw [add_comm])
  refine disjoint_left.2 fun q hq hc => ?_
  unfold core at hc
  rw [ite_eq_left hb] at hc
  obtain ⟨τ, hτ, rfl⟩ := hm
  rw [N1_1J.part_finish] at hf
  rw [N15_1.trace_part _ le_rfl hτ.1 hτ.2] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  obtain ⟨α, β, hα, hβ, hαβ, e1, e2⟩ := rev_times M.simple ⟨hs.1, hs.2.trans hτ.2⟩ hτ hs.2
  have kα := hκ.maps hα
  have kβ := hκ.maps hβ
  have f1 := hrun α hα
  have f2 := hrun β hβ
  rw [e1] at f1
  rw [e2] at f2
  have n2 : (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev).run (κ β) ∈ Φ.b.near (-(6 * Φ.L)) := by rw [f2]; exact (zn _ _).2 hc
  have lt : κ β < t := not_le.1 fun h => h3 _ ⟨h, kβ.2⟩ (N11_4Rdn.near_mono (by linarith) n2)
  have t0 : 0 < t := kβ.1.trans_lt lt
  have hk : κ α ≤ κ β := hκ.mono hα hβ hαβ
  have uI : ∀ u ∈ I, u ≤ κ β → u / t ∈ I ∧ t * (u / t) = u := fun u hu h =>
    ⟨⟨div_nonneg hu.1 t0.le, (div_le_one t0).2 (h.trans lt.le)⟩, mul_div_cancel₀ _ t0.ne'⟩
  obtain ⟨a1, a2⟩ := uI _ kα hk
  obtain ⟨b1, b2⟩ := uI _ kβ le_rfl
  refine st.2 _ a1 _ b1 (div_le_div_of_nonneg_right hk t0.le) ?_ ?_
  · rw [N17_1Fin.part_run _ ht a1, a2, f1]
    exact fun h => hf (N11_4Rdn.near_mono (by linarith) ((zn _ _).1 h))
  · rw [N17_1Fin.part_run _ ht b1, b2]; exact n2

/-- The times in the last part of the arc at an end without a box. -/
theorem last_part (M : Φ.Mid y c) {d : Curve} (hd : d.Prefix (Φ.arc c).rev) (h : Disjoint ((Φ.arc c).rev.after d).trace (Φ.b.near (Φ.h Φ.b - 40 * Φ.L)))
    (hm : m.Prefix (Φ.arc c)) {q : Sph} (hq : q ∈ m.trace) (hn : q ∈ wnd Φ Φ.b) :
    ∃ α β, α ∈ I ∧ β ∈ I ∧ α ≤ β ∧ (Φ.arc c).rev.run α = m.finish ∧ (Φ.arc c).rev.run β = q ∧ d.trace ⊆ (Φ.arc c).rev.trace ∧ ∀ u ∈ Icc 0 β, (Φ.arc c).rev.run u ∈ d.trace := by
  have sQ : (Φ.arc c).rev.Simple := N14_1.simple_rev M.simple
  obtain ⟨τ, hτ, rfl⟩ := hm
  rw [N15_1.trace_part _ le_rfl hτ.1 hτ.2] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  obtain ⟨α, β, hα, hβ, hαβ, e1, e2⟩ := rev_times M.simple ⟨hs.1, hs.2.trans hτ.2⟩ hτ hs.2
  refine ⟨α, β, hα, hβ, hαβ, by rw [e1, N1_1J.part_finish], e2, N11_4Shb.pre_sub hd, fun u hu => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hd
  rw [N1_1.after_part _ ht (N11_4Shb.lc_pos (N11_4Shb.simple_nt sQ)), N15_1.trace_part _ ht.1 ht.2 le_rfl] at h
  have lt : β < t := not_le.1 fun h' => disjoint_left.1 h ⟨β, ⟨h', hβ.2⟩, e2⟩ hn
  rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
  exact ⟨u, ⟨hu.1, hu.2.trans lt.le⟩, rfl⟩

/-- At an end where the walk runs along the wall. -/
theorem off_flat (S : N11_4Sch.Site Φ Dm) (hb : Flat Φ.i Φ.b Φ.u) (hnb : ¬Boxed Φ.i Φ.b Φ.u) (M : Φ.Mid y c) (hm : m.Prefix (Φ.arc c)) (hf : m.finish ∉ wnd Φ Φ.b) :
    Disjoint m.trace (core Φ Φ.b) := by
  have L0 := S.geo.pos
  have sQ : (Φ.arc c).rev.Simple := N14_1.simple_rev M.simple
  have cQ := N17_2Window.continuous_run (Φ.arc c).rev
  obtain ⟨d, hd, h1, h2, -⟩ := M.free₁ hnb
  refine disjoint_left.2 fun q hq hc => ?_
  unfold core at hc
  rw [ite_eq_right hnb] at hc
  obtain ⟨α, β, hα, hβ, hαβ, e1, e2, -, h3⟩ := last_part M hd h1 hm hq hc
  have ray : ∀ u ∈ Icc 0 β, (Φ.arc c).rev.run u ∈ closure Φ.s.physicalRay := fun u hu => h2 hb (h3 u hu)
  have hV := M.hit
  rw [(V_flat (act_flat hb)).1, ← N11_4Sdc.rev_run0] at hV
  obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l, Φ.h Φ.b - 40 * Φ.L < l ∧ l < Φ.h Φ.b ∧ q ∈ Φ.b.near l := by
    rcases near_iff.1 hc with h | ⟨a1, a2, a3⟩
    · exact ⟨Φ.h Φ.b - 20 * Φ.L, by linarith, by linarith, near_iff.2 (Or.inl h)⟩
    · obtain ⟨l, b1, b2⟩ := exists_between (lt_min a3 (show Φ.h Φ.b - 40 * Φ.L < Φ.h Φ.b by linarith))
      exact ⟨l, b1, b2.trans_le (min_le_right _ _), near_iff.2 (Or.inr ⟨a1, a2, b2.trans_le (min_le_left _ _)⟩)⟩
  have hp : (Φ.arc c).rev.run α ∉ Φ.b.near l := fun h => hf (e1 ▸ N11_4Rdn.near_mono hl1.le h)
  obtain ⟨v₁, g1, g2⟩ := N11_4Arv.meets_level (e := Φ.b) (D := -l) hα.1 cQ.continuousOn (by rw [neg_neg]; exact level_near hl2 hV) (by rw [neg_neg]; exact hp)
  obtain ⟨v₂, g3, g4⟩ := N11_4Arv.meets_level (e := Φ.b) (D := -l) (F := fun u => (Φ.arc c).rev.run (β - u)) (s := β - α) (sub_nonneg.2 hαβ)
    (cQ.comp (continuous_const.sub continuous_id)).continuousOn (by rw [neg_neg, sub_zero, e2]; exact hl3) (by rw [neg_neg, sub_sub_cancel]; exact hp)
  rw [neg_neg] at g2 g4
  have i1 : v₁ ∈ I := ⟨g1.1, g1.2.trans hα.2⟩
  have i2 : β - v₂ ∈ I := ⟨by linarith [g3.2, hα.1], by linarith [g3.1, hβ.2]⟩
  have h5 : v₁ = β - v₂ := sQ i1 i2 (ray_unique (ray _ ⟨g1.1, g1.2.trans hαβ⟩) (ray _ ⟨i2.1, by linarith [g3.1]⟩) g2 g4)
  have h6 : v₁ = α := le_antisymm g1.2 (by rw [h5]; linarith [g3.2])
  rw [h6, e1] at g2
  exact hf (level_near hl1 g2)

/-- The gate of the other end does not hold its end point. -/
theorem tip_V (G : Geo Φ) : Φ.b.turn (pt 0) ∉ Φ.V Φ.b := by
  intro h
  by_cases ha : Φ.b.activePart Φ.u Φ.i
  · rw [(N11_4Sdj.V_act ha).1] at h
    have T := G.tube Φ.b (N11_4Sdj.act_ne ha)
    obtain ⟨q, hq, e⟩ := h
    refine tip_off Φ.b ?_
    rw [← e]
    exact (dilationHomeo_mem_half (Real.exp_pos _) q).2 (T.box.2.2 (image_mono (fun _ h => h.1) hq))
  · rw [(V_flat ha).1] at h
    obtain ⟨h1, h2, -⟩ := N12_2Fin.level_iff.1 h
    rw [N11_4Sdj.turn_zero] at h1 h2
    cases ea : Φ.b
    · rw [ea] at h1; exact h1 rfl
    · rw [ea] at h2; exact h2 rfl

/-- **Where the walk repeats the first walk.** -/
theorem off_twin (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) (F : Fair x (sd Φ) w φ c) (hb : Twin Φ.i Φ.b Φ.u) (hnb : ¬Boxed Φ.i Φ.b Φ.u) (M : Φ.Mid y c)
    (hm : m.Prefix (Φ.arc c)) (r1 : 0 < r₁) (hw : 0 < w.val r₁) (hf : m.finish = fp (sd Φ) φ r₁) (hV : fp (sd Φ) φ r₁ ∉ Φ.V Φ.b) : Disjoint m.trace (core Φ Φ.b) := by
  have G := S.geo
  have K := lane P.bef P.mid.1 P.bd.bed
  have hi : Φ.i = false := hb.1
  have hy := P.bef hi
  have sy : y.Simple := ((firstTest_iff y).1 hy).1
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  have ea : Φ.a = .top := by unfold Strand.a; rw [hi]; rfl
  have eY : flank Φ y = y.rev := by unfold flank eta; rw [ea, hi]; rfl
  have sY : (flank Φ y).Simple := flank_simple K
  have tY : (flank Φ y).trace = y.trace := by rw [eY]; exact N11_4Rdn.trace_rev' y
  obtain ⟨d, hd, h1, -, h2⟩ := M.free₁ hnb
  have h2 := h2 hb
  -- the times of `y`
  obtain ⟨θ, -, -, g2, -⟩ := all_times G.first first_before (first_test hy)
  have h4 := (read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first sy g2).2 Φ.b
  have hθ : θ Φ.b ∈ I := (g2 Φ.b).memσ
  rw [(V_twin hb).1] at h4
  have h5 : N14_1.cutToRead Φ.b (Φ.V Φ.b) y = y.part 0 (θ Φ.b) := by
    refine Eq.trans h4 ?_
    rw [eb]; rfl
  have h6 : (Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y) = y.part (θ Φ.b) 1 := by
    rw [h5, ← N1_1.after_part _ hθ (N11_4Shb.lc_pos (N11_4Shb.simple_nt sy)), eb]; rfl
  rw [h6] at h2
  have dy : d.trace ⊆ y.run '' Icc (θ Φ.b) 1 := by
    rw [← N15_1.trace_part y hθ.1 hθ.2 le_rfl]; exact N11_4Shb.pre_sub h2
  have d0 : d.start = y.run (θ Φ.b) := (N11_4Shb.pre_start h2).trans (N31_6.start_part y _ _)
  have d1 : d.start ∈ Φ.V Φ.b := by rw [N11_4Shb.pre_start hd, show (Φ.arc c).rev.start = (Φ.arc c).finish from N11_4Sdc.rev_run0 _]; exact M.hit
  refine disjoint_left.2 fun q hq hc => ?_
  unfold core at hc
  rw [ite_eq_right hnb] at hc
  obtain ⟨α, β, hα, hβ, hαβ, e1, -, dQ, h3⟩ := last_part M hd h1 hm hq hc
  have md : m.finish ∈ d.trace := e1 ▸ h3 α ⟨hα.1, hαβ⟩
  obtain ⟨ρ, hρ, e2⟩ := dy md
  -- the point at the gate
  obtain ⟨r₂, r2, e3⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ fp (sd Φ) φ r₂ = d.start := by
    have cl : (alongRay (sd Φ)).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _
    have h7 : d.start ∈ ((alongRay (sd Φ)).map φ).trace := by
      rw [show (alongRay (sd Φ)).map φ = flank Φ y from K.wall, tY, d0]; exact ⟨_, hθ, rfl⟩
    rw [N19_2.trace_map_eq cl K.chart.2, N10_7Fin.rim_trace] at h7
    obtain ⟨p, hp, e⟩ := h7
    rcases hp with rfl | rfl | ⟨v, hv, rfl⟩
    · refine absurd ((N11_4Shb.gate_wnd G Φ.b).1 d1) (disjoint_left.1 (N11_4Shb.wnd_dj G) ?_)
      rw [← e, K.launch]; exact N11_4Shb.start_near _ _
    · refine absurd d1 ?_
      rw [← e, (N11_4Sch.lane_of P.mid.1 P.bd.bed).goal]; exact tip_V G
    · refine ⟨(sd Φ).sign * v, hv, ?_⟩
      show φ (realPt _) = _
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact e
  obtain ⟨τ₁, t1, a1, a2⟩ := flank_clock K r1
  obtain ⟨τ₂, t2, b1, b2⟩ := flank_clock K r2
  -- the gate comes later on the flank
  have lt : r₁ < r₂ := by
    by_contra hle
    obtain ⟨σ, hσ, e4⟩ := a2 r₂ r2.le (not_lt.1 hle)
    obtain ⟨α', β', hα', hβ', hle', e5, e6⟩ := rev_times sy hθ ⟨hθ.1.trans hρ.1, hρ.2⟩ hρ.1
    rw [← eY] at e5 e6
    have h7 : α' = τ₁ := sY hα' t1 (e5.trans (e2.trans (hf.trans a1.symm)))
    have h8 : β' = σ := sY hβ' ⟨hσ.1, hσ.2.trans t1.2⟩ (e6.trans (d0.symm.trans (e3.symm.trans e4.symm)))
    have h9 : σ = τ₁ := le_antisymm hσ.2 (by rw [← h7, ← h8]; exact hle')
    rw [h9, a1, e3] at e4
    exact hV (e4 ▸ d1)
  -- the walk runs along the flank up to there
  have run : ∀ v ∈ Icc r₁ r₂, fp (sd Φ) φ v ∈ c.trace := fun v hv => by
    have v0 : 0 < v := r1.trans_le hv.1
    obtain ⟨τ, tI, c1, c2⟩ := flank_clock K v0
    obtain ⟨σ₁, hσ₁, e4⟩ := c2 r₁ r1.le hv.1
    obtain ⟨σ₂, hσ₂, e5⟩ := b2 v v0.le hv.2
    have h7 : σ₂ = τ := sY ⟨hσ₂.1, hσ₂.2.trans t2.2⟩ tI (e5.trans c1.symm)
    have h8 : (flank Φ y).run τ ∈ d.trace := by
      refine conn_btw sY (isPreconnected_Icc.image _ (N17_2Window.continuous_run d).continuousOn) ?_ ⟨hσ₁.1, hσ₁.2.trans tI.2⟩ t2 ?_ ?_ hσ₁.2 (h7 ▸ hσ₂.2)
      · rw [tY]; exact dy.trans (image_mono (Icc_subset_Icc hθ.1 le_rfl))
      · rw [e4, ← hf]; exact md
      · rw [b1, e3]; exact start_mem d
    rw [← c1]
    have h9 := dQ h8
    rw [N11_4Rdn.trace_rev'] at h9
    rw [← (N11_4Shb.rest_start (Φ := Φ) c).2, trace_join (N11_4Shb.rest_start c).1]
    exact Or.inr (N11_4Shb.pre_sub (N11_4Shb.thr_pre _ _) h9)
  obtain ⟨r', hr', h7⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right w r₁)
  have hr' : r₁ < r' := hr'
  obtain ⟨p, p1, p2⟩ := exists_between (lt_min hr' lt)
  obtain ⟨p', p3, p4⟩ := exists_between p1
  obtain ⟨v, hv, h8⟩ := F.bare p' p (r1.trans p3) p4 fun v hv => run v ⟨p3.le.trans hv.1, hv.2.trans (p2.le.trans (min_le_right _ _))⟩
  have h9 : w.val v = w.val r₁ := h7 ⟨p3.trans_le hv.1, hv.2.trans_lt (p2.trans_le (min_le_left _ _))⟩
  linarith

end IGBlueprint.Lib.N11_4Shm

end
