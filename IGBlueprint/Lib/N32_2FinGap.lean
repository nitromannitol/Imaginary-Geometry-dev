import IGBlueprint.Lib.N32_2FinDefs
import IGBlueprint.Lib.N32_1FinBr
import IGBlueprint.Lib.N31_7FinPair

/-!
# Node 32.2: finitely many seeds separate the pairs which are not close

`time_off`: before the merger with another ray, a ray has a point which is visited once and is not on the other ray.
`join_near`: the ray of any seed is joined nearby to a ray of a dyadic point.
`sep_two`: rays which come from two disjoint discs, and are joined there to two given rays, are separated in the order by one of
two seeds. The seeds are on both sides of a point of one of the two given rays, between the discs.
`gapStep`: the step `GapStep`, with the finite nets of 31.1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (Nets)
open IGBlueprint.Lib.N31_7Fin (Fork tr Sim sim_of_once Nb exists_nb opp_ports same_port joined_of_fork tr_closed)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {a b x y o : ℂ}

theorem pth_ne (W : World k e e' S) (ha : a ∈ S) (t : ℝ) : pth e a t ≠ a := fun h => by
  have h1 : Complex.exp (line (e a) 0 t) + a = a := (exp_line (W.nL a ha) 0 t).trans h
  exact Complex.exp_ne_zero _ (add_eq_right.1 h1)

/-- **A simple point off the other ray before the merger.** -/
theorem time_off (W : World k e e' S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {p₀ q₀ : ℝ} (hpq₀ : p₀ < q₀)
    (h : ∀ s t, Mat (pth e a) (pth e b) s t → q₀ ≤ s) :
    ∃ t ∈ Ioo p₀ q₀, Sim (pth e a) t ∧ pth e a t ∉ tr (pth e b) b := by
  have Ha := W.hub ha
  have Hb := W.hub hb
  have hx := W.ridge ha
  obtain ⟨β, hβc, hβ⟩ := exists_log hx.cont (W.neL a ha b hb hab)
  let N : ℤ × Bool → Set ℝ := fun m => if m.2 then β ⁻¹' range (line (e b) m.1) else
    if m.1 = 0 then ∅ else line (e a) 0 ⁻¹' range (line (e a) m.1)
  obtain ⟨t, ht, htN⟩ := N31_7Fin.exists_off (N := N) (fun m => by
    simp only [N]
    split_ifs
    · exact (closed_line Hb.nice _).preimage hβc
    · exact isClosed_empty
    · exact (closed_line Ha.nice _).preimage (properLine Ha.nice 0).cont) hpq₀ (fun m p q hp hpq hq hsub => by
    simp only [N] at hsub
    split_ifs at hsub with h1 h2
    · exact no_run_before W ha hb hβc hβ hpq (fun s t hm => hq.trans_le (h s t hm)) m.1 (image_subset_iff.2 hsub)
    · exact hsub ⟨le_rfl, hpq.le⟩
    · exact no_run Ha (Ne.symm h2) hpq (image_subset_iff.2 hsub))
  refine ⟨t, ht, sim_of_once hx (pth_ne W ha t) (fun q hq he => ?_), ?_⟩
  · have h1 : Complex.exp (line (e a) 0 q) = Complex.exp (line (e a) 0 t) := by
      have h2 := congrFun (prj_line Ha.nice 0 a) q
      have h3 := congrFun (prj_line Ha.nice 0 a) t
      exact add_right_cancel (b := a) (h2.trans (he.trans h3.symm))
    obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1.symm
    have h2 : line (e a) 0 t = line (e a) n q := by rw [hn, ← N31_6Fin.line_turn, zero_add]
    by_cases h0 : n = 0
    · rw [h0] at h2; exact hq ((properLine Ha.nice 0).inj h2.symm)
    · refine htN (n, false) ?_
      simp only [N, h0, ite_false, Bool.false_eq_true]
      exact ⟨q, h2.symm⟩
  · rintro (he | ⟨q, hq⟩)
    · exact W.neL a ha b hb hab t he
    · have h1 : Complex.exp (β t) = Complex.exp (line (e b) 0 q) := by
        have h2 := congrFun hβ t
        have h3 := congrFun (prj_line Hb.nice 0 b) q
        exact add_right_cancel (b := b) (h2.trans (hq.symm.trans h3.symm))
      obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1
      refine htN (n, true) ?_
      simp only [N, ite_true]
      exact ⟨q, by rw [hn, ← N31_6Fin.line_turn, zero_add]⟩

/-- **Every ray is joined nearby to a ray of a dyadic point.** -/
theorem join_near (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : Fork (pth e x) (pth e)) (hx : x ∈ S) {δ : ℝ}
    (hxo : x ∈ ball o δ) : ∃ u ∈ dyadicSeeds ⊤, u ∈ ball o δ ∧ Joined (pth e x) (pth e u) (ball o δ) := by
  have hr := W.ridge hx
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hr.bot.eventually (isOpen_ball.mem_nhds hxo))
  obtain ⟨b, hb, hxb⟩ : ∃ b ∈ dyadicSeeds ⊤, x ≠ b := by
    obtain ⟨b, h1, h2⟩ := dense_dy.inter_open_nonempty {x}ᶜ isOpen_compl_singleton ⟨x + 1, by simp⟩
    exact ⟨b, h2, fun h => h1 h.symm⟩
  obtain ⟨s₀, t₀, -, hl⟩ := least W hx (hS hb) hxb
  obtain ⟨t, ht, hsim, -⟩ := time_off W hx (hS hb) hxb (show min s₀ (B - 1) - 1 < min s₀ (B - 1) by linarith)
    fun s t h => (min_le_left _ _).trans (hl s t h).1
  have htB : t < B - 1 := ht.2.trans_le (min_le_right _ _)
  obtain ⟨f, hf⟩ := exists_flat (hr.arc t)
  have hO : ball o δ ∩ (closure (pth e x '' (Ioo (t - 1) (t + 1))ᶜ))ᶜ ∈ 𝓝 (pth e x t) :=
    inter_mem (isOpen_ball.mem_nhds (hB t (by linarith)))
      (isClosed_closure.isOpen_compl.mem_nhds (hsim _ (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨u, hu, huO, -, s', t', hm, h1⟩ := hF t hsim f hf _ hO .right
  refine ⟨u, hu, huO.1, s', t', hm, fun r hr => hB r (hr.trans ?_), fun r hr => (h1 r hr).1⟩
  by_contra hcon
  have h2 := (h1 t' le_rfl).2
  rw [← hm.pos] at h2
  exact h2 (subset_closure ⟨s', fun h => by linarith [h.2, not_le.1 hcon], rfl⟩)

/-- **The two seeds next to a point of the first ray.** -/
theorem sep_core (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : Fork (pth e a) (pth e)) (ha : a ∈ S) (hb : b ∈ S)
    {B₁ B₂ : Set ℂ} {t : ℝ} (h1 : IsClosed B₁) (h2 : IsClosed B₂) (hsim : Sim (pth e a) t) (hp1 : pth e a t ∉ B₁)
    (hp2 : pth e a t ∉ B₂) (hoff : pth e a t ∉ tr (pth e b) b) : ∃ Z ⊆ S, Z.Finite ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∈ B₁ → y ∈ B₂ → Joined (pth e x) (pth e a) B₁ → Joined (pth e y) (pth e b) B₂ →
        ∃ z ∈ Z, (Lt e x z ∧ Lt e z y) ∨ (Lt e y z ∧ Lt e z x) := by
  have hra := W.ridge ha
  set p := pth e a t with hp
  obtain ⟨f, hf⟩ := exists_flat (hra.arc t)
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 (h1.union h2).isOpen_compl p (fun h => h.elim hp1 hp2)
  have hO : ball p ρ ∩ (tr (pth e b) b)ᶜ ∈ 𝓝 p :=
    inter_mem (ball_mem_nhds _ hρ) ((tr_closed (W.ridge hb)).isOpen_compl.mem_nhds hoff)
  obtain ⟨N, hN, hNO⟩ := exists_nb hsim hf hO
  have hN1 : N ⊆ ball p ρ := fun w hw => (hNO hw).1
  have hN2 : ∀ w ∈ N, w ∉ B₁ := fun w hw h => hρB (hN1 hw) (Or.inl h)
  have hN2' : ∀ w ∈ N, w ∉ B₂ := fun w hw h => hρB (hN1 hw) (Or.inr h)
  have hN3 : ∀ w ∈ N, w ∉ tr (pth e b) b := fun w hw => (hNO hw).2
  have hdist : ∀ z ∈ B₁ ∪ B₂, ρ ≤ dist p z := fun z hz => by
    by_contra hcon
    exact hρB (mem_ball.2 ((dist_comm _ _).trans_lt (not_le.1 hcon))) hz
  obtain ⟨u, hu, huN, hus, mu⟩ := hF t hsim f hf N (hN.opn.mem_nhds hN.mem) .right
  obtain ⟨u', hu', huN', hus', mu'⟩ := hF t hsim f hf N (hN.opn.mem_nhds hN.mem) .left
  have huS := hS hu
  have huS' := hS hu'
  have hJ : Joined (pth e u) (pth e u') N := joined_of_fork hN (W.ridge huS) mu mu' (W.ridge huS')
  refine ⟨{u, u'}, insert_subset huS (singleton_subset_iff.2 huS'), (finite_singleton _).insert _, ?_⟩
  intro x hx y hy hxB hyB hxa hyb
  have ux : u ≠ x := fun h => hN2 u huN (h ▸ hxB)
  have ux' : u' ≠ x := fun h => hN2 u' huN' (h ▸ hxB)
  have uy : u ≠ y := fun h => hN2' u huN (h ▸ hyB)
  have uy' : u' ≠ y := fun h => hN2' u' huN' (h ▸ hyB)
  -- about `x` the walls are different
  have key1 : Lt e u x ∧ Lt e x u' := by
    obtain ⟨s₁, t₁, m1, n1, n1'⟩ := hxa
    have ht : t₁ < t := by
      by_contra hcon
      exact hp1 (n1' t (not_lt.1 hcon))
    obtain ⟨σ, hNz, hσ⟩ := hN.of_mat m1 ht fun r hr h => hN2 _ h (n1 r hr)
    have hfk : ∀ {v : ℝ → ℂ}, (∃ s' t', Mat (pth e a) v s' t' ∧ ∀ r ≤ t', v r ∈ N) →
        ∃ s' t', Mat (pth e x) v s' t' ∧ ∀ r ≤ t', v r ∈ N := fun {v} ⟨s₂, t₂, m2, n2⟩ => by
      have h3 : t₁ ≤ s₂ := by
        by_contra hcon
        refine hN2 _ (n2 t₂ le_rfl) ?_
        rw [← m2.pos]
        exact n1' s₂ (not_le.1 hcon).le
      obtain ⟨s₃, -, m3, -⟩ := m1.symm.later h3
      exact ⟨s₃, t₂, m3.symm.trans m2, n2⟩
    have hσ' : pos (e x) x σ = p := hσ
    obtain ⟨i1, i2⟩ := opp_ports (W.hub hx) hNz
      (by rw [hσ']; exact hN1.trans (ball_subset_ball (hdist x (Or.inl hxB))))
      (W.arm huS hx ux) (W.arm huS' hx ux') ⟨huN, hus⟩ ⟨huN', hus'⟩ (hfk mu) (hfk mu')
    exact ⟨⟨ux, i1⟩, (antiStep k e e' S W x hx u' huS' ux'.symm).2 fun h => (idx_one W huS' hx ux' 0).1 i2 h.2⟩
  -- about `y` they are equal
  have key2 : Lt e u y ↔ Lt e u' y := by
    obtain ⟨s₁, t₁, m1, n1, -⟩ := hyb
    have hoffy : ∀ r, pos (e y) y r ∉ N := fun r hr => by
      rcases le_total r s₁ with h | h
      · exact hN2' _ hr (n1 r h)
      · obtain ⟨r', -, m2, -⟩ := m1.later h
        exact hN3 _ hr (Or.inr ⟨r', m2.pos.symm⟩)
    obtain ⟨i, hi, hi1⟩ := idx_unique W huS hy uy 0
    obtain ⟨j, hj, hj1⟩ := idx_unique W huS' hy uy' 0
    have hij := same_port (W.hub hy) hN.opn hN.conn hN.mem (hN1.trans (ball_subset_ball (hdist y (Or.inr hyB)))) hoffy
      (W.arm huS hy uy) (W.arm huS' hy uy') huN huN' hJ hi hj
    subst hij
    exact ⟨fun h => ⟨uy', (hi1 0 h.2) ▸ hj⟩, fun h => ⟨uy, (hj1 0 h.2) ▸ hi⟩⟩
  by_cases h : Lt e u y
  · exact ⟨u', by simp, Or.inl ⟨key1.2, key2.1 h⟩⟩
  · exact ⟨u, by simp, Or.inr ⟨(antiStep k e e' S W y hy u huS uy.symm).2 h, key1.1⟩⟩

/-- A path which starts in one of two disjoint closed sets and leaves it is outside of both for an interval. -/
theorem exists_between {v : ℝ → ℂ} {z : ℂ} (hv : Ridge v z) {B₁ B₂ : Set ℂ} (h1 : IsClosed B₁) (h2 : IsClosed B₂)
    (hd : Disjoint B₁ B₂) (hz : B₁ ∈ 𝓝 z) {s : ℝ} (hs : v s ∉ B₁) :
    ∃ p q, p < q ∧ q ≤ s ∧ ∀ r ∈ Ioo p q, v r ∉ B₁ ∧ v r ∉ B₂ := by
  by_cases h : ∃ r < s, v r ∉ B₁ ∧ v r ∉ B₂
  · obtain ⟨r, hr, h3, h4⟩ := h
    obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 ((h1.union h2).isOpen_compl.preimage hv.cont) r fun h => h.elim h3 h4
    refine ⟨r - ε, r, by linarith, hr.le, fun q hq => ?_⟩
    have h6 := h5 (show q ∈ ball r ε by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    exact ⟨fun h => h6 (Or.inl h), fun h => h6 (Or.inr h)⟩
  · push Not at h
    exfalso
    have h3 : IsPreconnected (v '' Iio s) := isPreconnected_Iio.image _ hv.cont.continuousOn
    have h4 : v '' Iio s ⊆ B₁ ∪ B₂ := by
      rintro _ ⟨r, hr, rfl⟩
      by_cases h5 : v r ∈ B₁
      · exact Or.inl h5
      · exact Or.inr (h r hr h5)
    obtain ⟨r₀, h5, h6⟩ := ((hv.bot.eventually hz).and (eventually_lt_atBot s)).exists
    have h7 : v '' Iio s ⊆ B₁ := by
      by_contra hcon
      obtain ⟨_, ⟨r, hr, rfl⟩, h8⟩ := not_subset.1 hcon
      obtain ⟨w, -, h9, h10⟩ := isPreconnected_closed_iff.1 h3 B₁ B₂ h1 h2 h4 ⟨_, ⟨r₀, h6, rfl⟩, h5⟩
        ⟨_, ⟨r, hr, rfl⟩, (h4 ⟨r, hr, rfl⟩).resolve_left h8⟩
      exact disjoint_left.1 hd h9 h10
    refine hs (h1.mem_of_tendsto (hv.cont.continuousWithinAt (s := Iio s) (x := s)) ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using h7 ⟨r, hr, rfl⟩

/-- **Two disjoint discs.** -/
theorem sep_two (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hF : ∀ v ∈ S, Fork (pth e v) (pth e)) (ha : a ∈ S) (hb : b ∈ S)
    {B₁ B₂ : Set ℂ} (h1 : IsClosed B₁) (h2 : IsClosed B₂) (hd : Disjoint B₁ B₂) (ha1 : B₁ ∈ 𝓝 a) (hb2 : B₂ ∈ 𝓝 b) :
    ∃ Z ⊆ S, Z.Finite ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∈ B₁ → y ∈ B₂ → Joined (pth e x) (pth e a) B₁ → Joined (pth e y) (pth e b) B₂ →
        ∃ z ∈ Z, (Lt e x z ∧ Lt e z y) ∨ (Lt e y z ∧ Lt e z x) := by
  have hab : a ≠ b := fun h => disjoint_left.1 hd (mem_of_mem_nhds ha1) (h ▸ mem_of_mem_nhds hb2)
  obtain ⟨s, t, hm, hl⟩ := least W ha hb hab
  by_cases h : pth e a s ∈ B₁
  · -- the second ray leaves its disc
    have h3 : pth e b t ∉ B₂ := fun h' => disjoint_left.1 hd h (hm.pos ▸ h')
    obtain ⟨p, q, hpq, hq, hout⟩ := exists_between (W.ridge hb) h2 h1 hd.symm hb2 h3
    obtain ⟨r, hr, hsim, hoff⟩ := time_off W hb ha hab.symm hpq fun s' t' h' => hq.trans (hl t' s' h'.symm).2
    obtain ⟨Z, hZ, hZf, h4⟩ := sep_core W hS (hF b hb) hb ha h2 h1 hsim (hout r hr).1 (hout r hr).2 hoff
    exact ⟨Z, hZ, hZf, fun x hx y hy hxB hyB hxa hyb => by
      obtain ⟨z, hz, h5⟩ := h4 y hy x hx hyB hxB hyb hxa
      exact ⟨z, hz, h5.symm⟩⟩
  · obtain ⟨p, q, hpq, hq, hout⟩ := exists_between (W.ridge ha) h1 h2 hd ha1 h
    obtain ⟨r, hr, hsim, hoff⟩ := time_off W ha hb hab hpq fun s' t' h' => hq.trans (hl s' t' h').1
    exact sep_core W hS (hF a ha) ha hb h1 h2 hsim (hout r hr).1 (hout r hr).2 hoff

/-- **Step `GapStep`.** -/
theorem gapStep : GapStep := by
  intro k e e' S W hS nL hF R ε hε
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, -, hCf, hC⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls hδ0
  choose J hJf hJ hnet using fun o => nL o δ hδ0
  have key : ∀ q : (ℂ × ℂ) × (ℂ × ℂ), ∃ Z ⊆ S, Z.Finite ∧
      (Disjoint (closedBall q.1.1 (2 * δ)) (closedBall q.1.2 (2 * δ)) → q.2.1 ∈ J q.1.1 → q.2.2 ∈ J q.1.2 →
      ∀ x ∈ S, ∀ y ∈ S, x ∈ closedBall q.1.1 (2 * δ) → y ∈ closedBall q.1.2 (2 * δ) →
        Joined (pth e x) (pth e q.2.1) (closedBall q.1.1 (2 * δ)) → Joined (pth e y) (pth e q.2.2) (closedBall q.1.2 (2 * δ)) →
          ∃ z ∈ Z, (Lt e x z ∧ Lt e z y) ∨ (Lt e y z ∧ Lt e z x)) := by
    rintro ⟨⟨o₁, o₂⟩, a, b⟩
    by_cases h : Disjoint (closedBall o₁ (2 * δ)) (closedBall o₂ (2 * δ)) ∧ a ∈ J o₁ ∧ b ∈ J o₂
    · have nb : ∀ {o p : ℂ}, p ∈ J o → closedBall o (2 * δ) ∈ 𝓝 p := fun {o p} hp =>
        mem_of_superset (isOpen_ball.mem_nhds (hJ o hp).2) ball_subset_closedBall
      obtain ⟨Z, h1, h2, h3⟩ := sep_two W hS hF (hS (hJ o₁ h.2.1).1) (hS (hJ o₂ h.2.2).1) isClosed_closedBall
        isClosed_closedBall h.1 (nb h.2.1) (nb h.2.2)
      exact ⟨Z, h1, h2, fun _ _ _ => h3⟩
    · exact ⟨∅, empty_subset _, finite_empty, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose Z hZS hZf hZ using key
  let I : Set ((ℂ × ℂ) × (ℂ × ℂ)) := (C ×ˢ C) ×ˢ ((⋃ o ∈ C, J o) ×ˢ (⋃ o ∈ C, J o))
  have hI : I.Finite := (hCf.prod hCf).prod ((hCf.biUnion fun o _ => hJf o).prod (hCf.biUnion fun o _ => hJf o))
  refine ⟨⋃ q ∈ I, Z q, iUnion₂_subset fun q _ => hZS q, hI.biUnion fun q _ => hZf q, ?_⟩
  -- every seed of the disc is joined to a point of a net
  have net : ∀ x ∈ S, ‖x‖ ≤ R → ∃ o ∈ C, x ∈ ball o δ ∧ ∃ j ∈ J o, Joined (pth e x) (pth e j) (closedBall o (2 * δ)) := by
    intro x hx hxR
    obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.1 (hC (show x ∈ closedBall 0 R by simpa using hxR))
    obtain ⟨u, hu, huo, h1⟩ := join_near W hS (hF x hx) hx hxo
    obtain ⟨j, hj, h2⟩ := hnet o u ⟨hu, huo⟩
    refine ⟨o, ho, hxo, j, hj, (h1.trans h2).widen (union_subset ?_ ball_subset_closedBall)⟩
    exact (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  intro x hx y hy hxR hyR hxy hlt
  obtain ⟨o₁, ho₁, hx1, a, ha, hxa⟩ := net x hx hxR
  obtain ⟨o₂, ho₂, hy2, b, hb, hyb⟩ := net y hy hyR
  have hdis : Disjoint (closedBall o₁ (2 * δ)) (closedBall o₂ (2 * δ)) := by
    refine closedBall_disjoint_closedBall ?_
    have h1 := dist_triangle4 x o₁ o₂ y
    have h2 : dist x o₁ < δ := hx1
    have h3 : dist y o₂ < δ := hy2
    rw [dist_comm o₂ y] at h1
    linarith
  have big : ∀ {p o : ℂ}, p ∈ ball o δ → p ∈ closedBall o (2 * δ) := fun hp =>
    ball_subset_closedBall (ball_subset_ball (by linarith) hp)
  obtain ⟨z, hz, h1⟩ := hZ ((o₁, o₂), (a, b)) hdis ha hb x hx y hy (big hx1) (big hy2) hxa hyb
  refine ⟨z, mem_iUnion₂.2 ⟨((o₁, o₂), (a, b)), ⟨⟨ho₁, ho₂⟩, mem_iUnion₂.2 ⟨o₁, ho₁, ha⟩, mem_iUnion₂.2 ⟨o₂, ho₂, hb⟩⟩, hz⟩, ?_⟩
  refine h1.resolve_right fun ⟨h2, h3⟩ => ?_
  have hzS := hZS _ hz
  exact (antiStep k e e' S W x hx y hy hlt.1).1 hlt (transStep k e e' S W y hy z hzS x hx h2 h3)

end IGBlueprint.Lib.N32_2Fin
