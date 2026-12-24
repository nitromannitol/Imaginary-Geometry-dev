import IGBlueprint.Lib.N11_4SqpSep
import IGBlueprint.Lib.N11_4SqgRoot
import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4ScwRea
import IGBlueprint.Lib.N11_4SsrLan
import IGBlueprint.Lib.N11_4SsbOnc

/-! # Node 11.4, `GateStep`, part T3: `ApartStep`, two gates of a state lie apart -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg

variable {A : Scheme} {Φ : Strand A} {z : Pt} {N₀ : ℕ} {B₀ : ℝ}

/-- In a lane, connected sets which join the two ends and the two banks meet. -/
theorem lane_cross {a : End} {s : Side} {η x : Curve} {t : Side} {φ : SphereMap} {V : Region} (L : N11_4Sdp.Lane a s η x t φ V) {M S : Set Sph}
    (hM : IsClosed M) (hMc : IsPreconnected M) (hMh : M ⊆ closure V) (hS : IsPreconnected S) (hSh : S ⊆ closure V) (hd : Disjoint S M)
    (h0 : a.turn (pt 0) ∈ S) (h1 : a.turn pole ∈ S) (hw : (M ∩ η.trace).Nonempty) (hx : (M ∩ x.openTrace).Nonempty) : False := by
  obtain ⟨p, pM, pw⟩ := hw
  obtain ⟨q, qM, qx⟩ := hx
  have ends : ∀ e : Sph, e = pt 0 ∨ e = pole → e ∈ S := fun e he => by
    rcases N11_4Ssr.ends_or a with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases he with rfl | rfl
    exacts [e0 ▸ h0, e1 ▸ h1, e1 ▸ h1, e0 ▸ h0]
  have po : p ∈ η.openTrace := by
    rcases N11_4Ssr.trace_cases L.chord pw with k | k | k
    exacts [absurd pM (disjoint_left.1 hd (ends p (Or.inl k))), absurd pM (disjoint_left.1 hd (ends p (Or.inr k))), k]
  rw [← L.bank_wall] at po
  rw [← L.bank_mid] at qx
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := po
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := qx
  have e2 : t.sign * t.sign = 1 := by cases t <;> simp [Side.sign]
  have hv' : 0 < t.sign * v := hv
  have hw' : t.sign * w < 0 := by
    have : 0 < t.opp.sign * w := hw
    have e : t.opp.sign = -t.sign := by cases t <;> simp [Side.sign, Side.opp]
    rw [e] at this; linarith
  have b : ∀ u : ℝ, t.sign * (t.sign * u) = u := fun u => by rw [← mul_assoc, e2, one_mul]
  refine N11_4Ssn.lane_sep L hM hMc hMh hS hSh hd (r₁ := t.sign * w) (u := 0) (r₂ := t.sign * v) (by rw [b]; exact qM) (by rw [b]; exact pM) ?_ hw' hv'
    (Or.inl (L.goal ▸ h1))
  rw [mul_zero]
  show φ (pt ((0 : ℝ) : ℂ)) ∈ S
  rw [Complex.ofReal_zero, L.launch]; exact h0

/-- **The chord of a state.** -/
theorem bed (h : Ready Φ N₀ B₀ z) : ∃ K, Bed z.d z.P.trace (wal Φ z.y) z.x.openTrace K (Φ.a.turn (pt 0)) := by
  obtain ⟨φ, V, L, h1, h2⟩ := h.lane
  have sub : z.P.trace ⊆ (way z.u z.m).trace := P_sub
  have hs : z.P.start = Φ.a.turn (pt 0) := (N11_3Fin.seg_ends (N11_3Fin.run_cont _) N11_3Fin.I0 (cut_mem _ _)).1.trans h.way.start
  have st : Φ.a.turn (pt 0) ∈ z.P.trace := hs ▸ ⟨0, N11_3Fin.I0, rfl⟩
  have hg : z.d.goal = Φ.a.turn pole := h.goal.trans (N11_4Ssn.ends_turn Φ).symm
  have rh : z.d.region ⊆ half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace) := by
    obtain ⟨w, -, hw⟩ := h.region
    rw [hw]; exact connectedComponentIn_subset _ _
  refine ⟨closure V,
    { good := h.good
      conn := isPreconnected_Icc.image _ (N11_3Fin.run_cont _)
      off := disjoint_left.2 fun p hp hp' => (rh hp').2 (Or.inr hp)
      sub := sub.trans h1
      rsub := closure_mono h2
      start := st
      launch := ?_
      goal := fun k => ?_
      cross := fun M S a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => ?_ }⟩
  · by_cases k : z.d.launch = (way z.u z.m).start
    · rw [k, h.way.start]; exact st
    · have := (N11_4Ssn.thr h.way.simple (N11_4Ssa.way_trace h (N11_4Ssa.launch_mem h)) k).2.2.1
      exact this ▸ ⟨1, N11_3Fin.I1, rfl⟩
  · have := (rh k).1
    rw [h.goal] at this
    exact N11_4Ssn.end_out _ this
  · exact lane_cross L a1 a2 a3 a4 a5 a6 a7 (hg ▸ a8) (N11_4Ssn.wal_eq (Φ := Φ) z.x z.y ▸ a9) a10

/-- The second rail of the first two gates lies on the path. -/
theorem bk₂_path (h : Ready Φ N₀ B₀ z) {j : Fin 3} (hj : j ≠ 2) : bk₂ Φ j z ⊆ z.P.trace := by
  unfold bk₂
  rw [ite_eq_right hj]
  split_ifs with hb
  · exact cross_sub h fun hi => (h.idle hi).1 hb
  · exact inter_subset_left

theorem rails_of {δ H : ℝ} {j : Fin 3} {g : ℂ → Sph} (F : Fit Φ δ H z j g) :
    ∃ c c' : ℝ, (c = 0 ∨ c = 1) ∧ (c' = 0 ∨ c' = 1) ∧ c ≠ c' ∧ g (tp c) ∈ bk₁ Φ j z ∧ g (tp c') ∈ bk₂ Φ j z := by
  have h0 : tp 0 ∈ long := trans_long (tp_trans (by simp))
  have h1 : tp 1 ∈ long := trans_long (tp_trans (by simp))
  rcases F.rails with ⟨r, r'⟩ | ⟨r, r'⟩
  exacts [⟨0, 1, Or.inl rfl, Or.inr rfl, zero_ne_one, r _ h0 rfl, r' _ h1 rfl⟩, ⟨1, 0, Or.inr rfl, Or.inl rfl, one_ne_zero, r _ h1 rfl, r' _ h0 rfl⟩]

/-- A gate between two arcs lies in the closed half plane off the two sets. -/
theorem gate_off {N C : Set Sph} {a b : Curve} {δ : ℝ} {g : ℂ → Sph} (h : RefGate N C a b δ g) (hs : a.trace ∪ b.trace ⊆ closure half) :
    g '' long ⊆ closure half \ (N ∪ C) := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases h0 : p.im = 0 ∨ p.im = 1
  · have := h.on hp h0
    exact ⟨hs this.1, this.2⟩
  · push Not at h0
    obtain ⟨N', C', -, h2, h3, G⟩ := h
    have := G.inside p hp ⟨lt_of_le_of_ne hp.2.1 (Ne.symm h0.1), lt_of_le_of_ne hp.2.2 h0.2⟩
    unfold N11_4Sqg.cutOf at this
    simp only [mem_compl_iff, mem_union, not_or, not_not] at this
    exact ⟨subset_closure this.1.1.1.1, fun k => k.elim (fun k => this.1.1.1.2 (h2 k)) fun k => this.1.1.2 (h3 k)⟩

theorem up_inj (Φ : Strand A) (e : End) : Function.Injective (up Φ e) := (dilationHomeo (Real.exp_pos (e.sign * Φ.h e)).ne').injective

theorem dil_maps {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) (closure half) (closure half) :=
  MapsTo.closure (fun _ hz => (dilationHomeo_mem_half hr _).2 hz) (N17_2Rev.continuous_dilation hr)

theorem up_half (Φ : Strand A) (e : End) : MapsTo (up Φ e) (closure half) (closure half) := dil_maps (Real.exp_pos _)

theorem up_off (Φ : Strand A) (e : End) {S : Set Sph} {g : ℂ → Sph} (h : g '' long ⊆ closure half \ S) : (up Φ e ∘ g) '' long ⊆ closure half \ up Φ e '' S := by
  rintro _ ⟨p, hp, rfl⟩
  have := h ⟨p, hp, rfl⟩
  exact ⟨up_half Φ e this.1, fun k => this.2 ((up_inj Φ e).mem_set_image.1 k)⟩

/-- **`ApartStep`.** -/
theorem apartStep : ApartStep := by
  intro A Φ N₀ B₀ H H' δ z j j' N C N' C' a b a' b' g g' hz ha ha' hlt S S' hd G G' F F' hw
  obtain ⟨K, B⟩ := bed hz.1
  have arcs : ∀ {N C : Set Sph} {a b : Curve} (o : Bool), Arc N C a → Arc N C b → (lft o a b).trace ∪ (rgt o a b).trace ⊆ closure half := fun o h1 h2 => by
    rw [lft_rgt]; exact union_subset h1.sub h2.sub
  have o1 := gate_off G (arcs _ S.arc₁ S.arc₂)
  have o2 := gate_off G' (arcs _ S'.arc₁ S'.arc₂)
  have u1 := up_off Φ (gEnd Φ j) o1
  have u2 := up_off Φ (gEnd Φ j') o2
  have hj2 : j ≠ 2 := by omega
  have eg : gEnd Φ j = Φ.a := ite_eq_right hj2
  obtain ⟨c, c₁, hc, hc₁, -, r1, r2⟩ := rails_of F
  obtain ⟨c', c₂, hc', hc₂, hne, r3, r4⟩ := rails_of F'
  have rp := bk₂_path hz.1 hj2 r2
  have c1 : Cuts false δ z.d (up Φ (gEnd Φ j) ∘ g) := by
    have := F.cuts
    rwa [show farOf j = false from decide_eq_false hj2] at this
  have xP : ∀ q ∈ z.x.openTrace, q ∉ z.P.trace := fun q hq hq' => disjoint_left.1 hz.1.way.off (P_sub hq') hq
  -- the first rails
  have k1 : ∀ q, q ∈ bk₁ Φ j z → q ∉ z.P.trace ∧ (j = 0 → q ∈ wal Φ z.y) ∧ (j ≠ 0 → q ∈ z.x.openTrace) := fun q hq => by
    unfold bk₁ at hq
    by_cases h0 : j = 0
    · rw [ite_eq_left h0] at hq
      exact ⟨hq.2, fun _ => hq.1, fun k => absurd h0 k⟩
    · rw [ite_eq_right h0] at hq
      exact ⟨xP q hq, fun k => absurd k h0, fun _ => hq⟩
  have k2 : (up Φ (gEnd Φ j') ∘ g') (tp c') ∈ z.x.openTrace := by
    have h0 : j' ≠ 0 := by omega
    unfold bk₁ at r3
    rwa [ite_eq_right h0] at r3
  rcases hw with ⟨rfl, w1, w2⟩ | ⟨rfl, w⟩
  · have e2 : gEnd Φ 2 = Φ.b := ite_eq_left rfl
    have dj : Disjoint ((up Φ (gEnd Φ j) ∘ g) '' long) ((up Φ (gEnd Φ 2) ∘ g') '' long) := disjoint_left.2 fun q hq hq' => by
      have h1 := u1 hq
      have h2 := u2 hq'
      rw [eg] at h1; rw [e2] at h2
      exact h2.2 (image_mono subset_union_right (w1 h1))
    have k3 : (up Φ (gEnd Φ 2) ∘ g') (tp c₂) ∈ wal Φ z.y \ z.P.trace := by
      unfold bk₂ at r4
      rwa [ite_eq_left rfl] at r4
    have c2 : Cuts true δ z.d (up Φ (gEnd Φ 2) ∘ g') := F'.cuts
    refine ⟨dj, ?_, front_far B c1 c2 dj hc₂ hc' hc₁ hne.symm k3.1 k3.2 k2 (xP _ k2) rp⟩
    by_cases h0 : j = 0
    · exact front_near B c1 c2 dj hc hc' (k1 _ r1).1 (xP _ k2) (Or.inl ⟨(k1 _ r1).2.1 h0, k2⟩)
    · exact front_near B c1 c2 dj hc hc₂ (k1 _ r1).1 k3.2 (Or.inr ⟨(k1 _ r1).2.2 h0, k3.1⟩)
  · have h0 : j = 0 := by omega
    subst h0
    have dj : Disjoint ((up Φ (gEnd Φ 0) ∘ g) '' long) ((up Φ (gEnd Φ 1) ∘ g') '' long) := disjoint_left.2 fun q hq hq' => by
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨p', hp', e⟩ := hq'
      have e' : g' p' = g p := up_inj Φ Φ.a e
      exact (o2 ⟨p', hp', rfl⟩).2 (e' ▸ w (o1 ⟨p, hp, rfl⟩))
    have c2 : Cuts false δ z.d (up Φ (gEnd Φ 1) ∘ g') := F'.cuts
    have r1' := k1 _ r1
    exact ⟨dj, front_near B c1 c2 dj hc hc' r1'.1 (xP _ k2) (Or.inl ⟨r1'.2.1 rfl, k2⟩),
      front_near B c2 c1 dj.symm hc' hc (xP _ k2) r1'.1 (Or.inr ⟨k2, r1'.2.1 rfl⟩)⟩

end IGBlueprint.Lib.N11_4Sqp
