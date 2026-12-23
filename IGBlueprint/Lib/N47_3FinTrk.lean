import IGBlueprint.Lib.N47_3FinFre

/-!
# Node 47.3, `ContStep`: the last letter of a plan

`TrackOn`: what is used about a walk after the time `σ₀` at which its last letter starts; as `N59_1Fin.Track`, which is the case `σ₀ = 0`.
`Run.track`: the path of a plan is such a walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Tip seen Cut LandsAt LineAt AccAt Near Restart Flow Along arc_open real_not_half line_not_acc)

local notation "𝕀" => unitInterval

/-- What is used about a walk `A` with the angle `θ` after the time `σ₀`. -/
structure TrackOn (C : Set Sample) (k θ : ℝ) (b : Steps) (g : HField) (r : ℝ) (S A : Curve) (σ₀ : ℝ) : Prop where
  time : σ₀ ∈ Ico (0 : ℝ) 1
  simple : A.Simple
  finish : A.finish = pole
  sub : A.trace ⊆ closure half
  off : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace
  root : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ realPt r
  land : ∀ t ∈ Ioo σ₀ 1, ∀ y : ℝ, A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → ∀ a ∈ Ico σ₀ t,
    (∀ s ∈ Ioo a t, A.run s ∈ half) → ∃ f θ', Tip r σ (seen S A t) y f θ' ∧ ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧
      ∃ h η Φ ϕ Z Y, Cut k g r σ S A a t u f θ' h η Φ ϕ Z Y
  arr : ∀ t ∈ Ioo σ₀ 1, ∀ y : ℝ, A.run t = realPt y → LandsAt A t ∨ LineAt A r t y ∨ AccAt A t
  go : ∀ t ∈ Ioo σ₀ 1, ∀ y : ℝ, A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) →
    (Near b k θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc t 1, A.part t q = linePiece y x) ∨
    (Near b k θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x →
        Restart C k b g r S A σ u x q))
  start : ∀ y : ℝ, A.run σ₀ = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) →
    (Near b k θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc σ₀ 1, A.part σ₀ q = linePiece y x) ∨
    (Near b k θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc σ₀ 1, Restart C k b g r S A σ σ₀ y q)

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}
  {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} {τ τ' : ℝ}

theorem half_of_translate {p : Sph} (h : translate (r : ℂ) p ∈ half) : p ∈ half := by
  have h1 := N5_2L.translate_half (a := ((-r : ℝ) : ℂ)) (Complex.ofReal_im _) h
  have h2 : translate ((-r : ℝ) : ℂ) (translate (r : ℂ) p) = p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + r + ((-r : ℝ) : ℂ)) = pt z; rw [Complex.ofReal_neg, add_neg_cancel_right]
  rwa [h2] at h1

/-- The walk before a landing, for a piece inside a flow stage. -/
theorem flow_land {S A : Curve} {g : HField} {t₀ t₁ t a y : ℝ} {F : SphereMap} {w : Word} {l : ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side}
    (h : Flow k C b i r g S A t₀ t₁ F q w l f θ X κ) (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y)
    (hσ : 0 < σ.sign * (y - r)) (ha0 : t₀ ≤ a) (hat : a < t) (hup : ∀ s ∈ Ioo a t, A.run s ∈ half) :
    ∃ f' θ', Tip r σ (seen S A t) y f' θ' ∧ ∀ s₀ < t, ∃ u ∈ Ioo a t, s₀ < u ∧ ∃ h' η Φ ϕ Z Y, Cut k g r σ S A a t u f' θ' h' η Φ ϕ Z Y := by
  refine ⟨_, _, h.tip ht ht1 hy hσ, fun s₀ hs₀ => ?_⟩
  have h1 : max a s₀ < t := max_lt hat hs₀
  have h2 : t₀ ≤ max a s₀ := ha0.trans (le_max_left _ _)
  have h3 := h.clk.mono (max a s₀) ⟨h2, h1.le.trans ht.2⟩ t ⟨ht.1.le, ht.2⟩ h1 ht1
  obtain ⟨j, hT1, hT2⟩ := N62_8Fin.rat_between h3
  obtain ⟨u, hu, hj⟩ := h.clk.surj _ ((ENNReal.coe_lt_coe.2 hT2).trans_le (h.time_le ht ht1))
  rw [← hj] at hT1 hT2
  have hu1 : u < 1 := hu.2.trans_le h.clk.le_one
  have h4 := h.clk.inv ⟨h2, h1.le.trans ht.2⟩ ⟨hu.1, hu.2.le⟩ (h1.trans ht1) hT1
  have h5 := h.clk.inv ⟨hu.1, hu.2.le⟩ ⟨ht.1.le, ht.2⟩ hu1 hT2
  have h6 : u ∈ Ioo a t := ⟨(le_max_left _ _).trans_lt h4, h5⟩
  exact ⟨u, h6, (le_max_right _ _).trans_lt h4, h.cut ha0 ht ht1 hy hσ hup h6 hj⟩

namespace Run

variable (H : Run k C b r v c ω N m i)
include H

/-- The letter does not change any more. -/
theorem stay {n₀ : ℕ} (h0 : (runOf k v c n₀).index = m) (hn : n₀ ≤ n) (hd : (runOf k v c n).state.done = false) : (runOf k v c n).index = m := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n _ ih =>
    by_cases he : (runOf k v c n).state.done = true
    · have h1 : runOf k v c (n + 1) = runOf k v c n := by rw [succ_eq, step_ended (Or.inl he)]
      rw [h1, he] at hd; exact Bool.noConfusion hd
    have he' : (runOf k v c n).state.done = false := by simpa using he
    have hidx := ih he'
    have hne := H.not_ended he' hidx
    rw [succ_eq] at hd ⊢
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · rw [step_flow hne (H.idx hidx) hr] at hd ⊢
      rcases lt_or_eq_of_le (le_top : ftime (runOf k v c n) k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have h2 : ¬ i.test (runOf k v c n).log ((runOf k v c n).state.strand k i.θ) ≤ ((runOf k v c n).state.strand k i.θ).life := fun h => by
          unfold ftime at ht
          rw [H.test] at h ht
          rw [top_le_iff.1 h, min_self] at ht; exact lt_irrefl _ ht
        exact (ite_eq_right h2).trans hidx
      · rw [flow_top ht] at hd; exact Bool.noConfusion hd
    · rw [step_walk hne (H.idx hidx) hr] at hd ⊢
      rcases lt_or_eq_of_le (le_top : wtime (runOf k v c n) k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        have h2 : ¬ i.walk (runOf k v c n).log (wside (runOf k v c n) k i) ≤ Outward.lengthToVertex ((runOf k v c n).state.turn k i.θ) (wside (runOf k v c n) k i) :=
          fun h => by
            unfold wtime at ht
            rw [H.walk] at h ht
            rw [top_le_iff.1 h, min_self] at ht; exact lt_irrefl _ ht
        exact (ite_eq_right h2).trans hidx
      · rw [walk_top ht] at hd; exact Bool.noConfusion hd

/-- At the end of the path the time is 1. -/
theorem one_of (ht : Time k r v c N n τ) (hd : (runOf k v c n).state.done = true) : τ = 1 := by
  refine H.simple ht.mem N43_4Fin.mem1 ?_
  rw [ht.run H.prg, (H.prg.st n).dead hd, H.prg.emb_pole]
  exact H.finish.symm

theorem off {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (way k r v c N).run t ∉ (stem r c).trace := by
  intro hm
  have h1 : (way k r v c N).run t ∈ (way k r v c N).trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  rw [(H.prg.way_facts N).2.2] at h1
  obtain ⟨z, hz, h2⟩ := h1
  have hS : (stem r c).trace = translate (r : ℂ) '' c.state.past.trace :=
    N19_2.trace_map_eq H.prg.fit.geo.sub (N5_2.continuous_translate _).continuousOn
  rw [hS, ← h2] at hm
  obtain ⟨p, hp, h3⟩ := hm
  have h4 : p = c.state.chart z := N47_2Fin.Pie.tr_inj r h3
  have h5 := N47_2Fin.seen_tip H.prg.fit.geo (H.prg.inSeen N hz) (h4 ▸ hp)
  have h6 : t = 0 := H.simple ⟨ht.1.le, ht.2.le⟩ N43_4Fin.mem0 (by
    rw [← h2, h5]; exact (H.prg.way_facts N).1.symm)
  exact ht.1.ne' h6

theorem root {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (way k r v c N).run t ≠ realPt r := fun h => by
  refine H.off ht ?_
  have hS : (stem r c).trace = translate (r : ℂ) '' c.state.past.trace :=
    N19_2.trace_map_eq H.prg.fit.geo.sub (N5_2.continuous_translate _).continuousOn
  rw [hS, h]
  refine ⟨pt 0, H.prg.fit.geo.start ▸ N7_3Fin.start_mem _, ?_⟩
  show pt (0 + (r : ℂ)) = _
  rw [zero_add]; rfl

/-- The start of a flow stage at a real point. -/
theorem flow_start (h0 : c.state.past.finish ∈ half) (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m)
    (hr : (runOf k v c n).state.runs k i.θ) (ha : At k b r v c ω n q f θ) (h1 : Time k r v c N n τ) (h2 : Time k r v c N (n + 1) τ')
    {y : ℝ} (hy : (way k r v c N).run τ = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    Near b k i.θ σ y (fun v => -2 < v) ∧ Restart C k b (shift ω (i.θ * chi k)) r (stem r c) (way k r v c N) σ τ y τ' := by
  obtain ⟨κ, hF, hm⟩ := H.flow_stage hd hidx hr ha h1 h2
  have hT : Tip r σ (seen (stem r c) (way k r v c N) τ) y f θ := by
    refine hF.pos.tip hy hσ (H.prg.free h0 n hd q f θ ha σ (y - r) hσ ?_)
    have h3 := hF.pos.run
    rw [hy] at h3
    exact N59_1Fin.pt_sub_eq (r := r) (z := (y : ℂ)) h3 |>.trans (by rw [← Complex.ofReal_sub]; rfl)
  refine ⟨hF.pos.near H.prg.hk.1 hT ((ready_iff.1 hr.2).2 σ), ?_⟩
  exact N59_1Fin.restart_self hF.pos hF.test (N59_1Fin.inj_path H.prg.hk hF.pos hF.ok) hm hT

/-- The start of a stage inside the last letter is a real point, and before a flow stage there is a line stage. -/
theorem before (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m) (hd' : (runOf k v c (n + 1)).state.done = false)
    (h1 : Time k r v c N n τ) (h2 : Time k r v c N (n + 1) τ') (hlt : τ' < 1) : (way k r v c N).run τ' ∉ half ∧
      ((runOf k v c (n + 1)).state.runs k i.θ → ∀ y : ℝ, (way k r v c N).run τ' = realPt y → LineAt (way k r v c N) r τ' y) := by
  obtain ⟨q, f, θ, ha⟩ := H.prg.exists_at hd
  obtain ⟨q', f', θ', ha'⟩ := H.prg.exists_at hd'
  by_cases hr : (runOf k v c n).state.runs k i.θ
  · obtain ⟨h3, h4⟩ := H.after_flow hd hidx hr hd'
    refine ⟨fun hm => h4 q' f' θ' ha' ?_, fun h => absurd h h3⟩
    have h5 : (way k r v c N).run τ' = translate (r : ℂ) (cha k v c (n + 1) (pt 0)) := by
      rw [h2.run H.prg, ← ((H.prg.st (n + 1)).live hd').1.geo.tip]; rfl
    rw [h5] at hm
    exact half_of_translate hm
  · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd hidx hr ha h1 h2
    have hI : τ' ∈ Ioc τ τ' := ⟨hL.lin.lt_end, le_rfl⟩
    refine ⟨fun hm => ?_, fun _ y hy => hL.lineAt hI hlt hy⟩
    obtain ⟨y, h3, -⟩ := hL.real hI hlt
    exact real_not_half y (h3 ▸ hm)

/-- A stage of the last letter with its time interval. -/
def Seg (k r : ℝ) (v : BoundaryPlan) (c : Outward) (N m n₀ n : ℕ) (τ τ' : ℝ) : Prop :=
  n₀ ≤ n ∧ (runOf k v c n).state.done = false ∧ (runOf k v c n).index = m ∧ Time k r v c N n τ ∧ Time k r v c N (n + 1) τ'

/-- The stages of the last letter cover the time after its start. -/
theorem cover {n₀ : ℕ} {σ₀ : ℝ} (hidx : (runOf k v c n₀).index = m) (h0 : Time k r v c N n₀ σ₀) (hN : n₀ ≤ N) {t : ℝ} (ht : t ∈ Ico σ₀ 1) :
    (∃ n τ τ', Seg k r v c N m n₀ n τ τ' ∧ t ∈ Ico τ τ') ∧ (σ₀ < t → ∃ n τ τ', Seg k r v c N m n₀ n τ τ' ∧ t ∈ Ioc τ τ') := by
  have key : ∀ (Q : ℝ → Prop), Q σ₀ → (∀ τ, 1 ≤ τ → ¬ Q τ) → ∃ n τ τ', Seg k r v c N m n₀ n τ τ' ∧ Q τ ∧ ¬ Q τ' := by
    intro Q hQ0 hQ1
    by_contra hc
    push Not at hc
    have hstep : ∀ n, n₀ ≤ n → n ≤ N → ∀ τ, Time k r v c N n τ → Q τ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        intro _ τ hτ
        have h1 := hτ.le H.prg H.simple h0 le_rfl
        have h2 := h0.le H.prg H.simple hτ le_rfl
        rwa [le_antisymm h1 h2]
      | succ n hn ih =>
        intro hnN τ' hτ'
        obtain ⟨τ, hτ⟩ := H.prg.exists_time (N := N) (r := r) (Nat.le_of_succ_le hnN)
        have hQ := ih (Nat.le_of_succ_le hnN) τ hτ
        have hd : (runOf k v c n).state.done = false := by
          by_contra hd
          exact hQ1 τ (H.one_of hτ (by simpa using hd)).ge hQ
        exact hc n τ τ' ⟨hn, hd, H.stay hidx hn hd, hτ, hτ'⟩ hQ
    obtain ⟨τ, hτ⟩ := H.prg.exists_time (r := r) (le_refl N)
    exact hQ1 τ (hτ.last H.prg H.simple).ge (hstep N hN le_rfl τ hτ)
  refine ⟨?_, fun hlt => ?_⟩
  · obtain ⟨n, τ, τ', hS, h1, h2⟩ := key (fun τ => τ ≤ t) ht.1 fun τ h1 h2 => absurd (h1.trans h2) (not_le.2 ht.2)
    exact ⟨n, τ, τ', hS, h1, not_le.1 h2⟩
  · obtain ⟨n, τ, τ', hS, h1, h2⟩ := key (fun τ => τ < t) hlt fun τ h1 h2 => absurd (h1.trans_lt h2) (not_lt.2 ht.2.le)
    exact ⟨n, τ, τ', hS, h1, not_lt.1 h2⟩

/-- The stage before a stage. -/
theorem prev {n₀ : ℕ} {σ₀ : ℝ} (hidx : (runOf k v c n₀).index = m) (h0 : Time k r v c N n₀ σ₀) (hS : Seg k r v c N m n₀ n τ τ') (hlt : σ₀ < τ)
    (hτ1 : τ < 1) : (way k r v c N).run τ ∉ half ∧
      ((runOf k v c n).state.runs k i.θ → ∀ y : ℝ, (way k r v c N).run τ = realPt y → LineAt (way k r v c N) r τ y) := by
  obtain ⟨h1, hd, h2, h3, h4⟩ := hS
  rcases h1.eq_or_lt with e | e
  · subst e; exact absurd (h3.le H.prg H.simple h0 le_rfl) (not_le.2 hlt)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hn' : n₀ ≤ n' := by omega
  have hd1 : (runOf k v c n').state.done = false := by
    by_contra hc
    have hc : (runOf k v c n').state.done = true := by simpa using hc
    have : runOf k v c (n' + 1) = runOf k v c n' := by rw [succ_eq, step_ended (Or.inl hc)]
    rw [this, hc] at hd; exact Bool.noConfusion hd
  by_cases hN : n' ≤ N
  · obtain ⟨τ₀, hτ₀⟩ := H.prg.exists_time (r := r) hN
    exact H.before hd1 (H.stay hidx hn' hd1) hd hτ₀ h3 hτ1
  · have h5 : runOf k v c (n' + 1) = runOf k v c N := atStage_ended (by omega) (Or.inl H.done)
    rw [h5, H.done] at hd; exact Bool.noConfusion hd

/-- **The path of a plan after the start of its last letter.** -/
theorem track (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (hT : c.state.past.finish ∈ half)
    {n₀ : ℕ} {σ₀ : ℝ} (hidx : (runOf k v c n₀).index = m) (h0 : Time k r v c N n₀ σ₀) (hN : n₀ ≤ N) (hσ₀ : σ₀ < 1) :
    TrackOn C k i.θ b (shift ω (i.θ * chi k)) r (stem r c) (way k r v c N) σ₀ where
  time := ⟨h0.mem.1, hσ₀⟩
  simple := H.simple
  finish := H.finish
  sub := H.prg.way_sub N
  off _ ht := H.off ht
  root _ ht := H.root ht
  land t ht y hy σ hσ a ha hup := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).2 ht.1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    have hlow : τ ≤ a := by
      by_contra hc
      push Not at hc
      exact (H.prev hidx h0 hS (ha.1.trans_lt hc) (htI.1.trans ht.2)).1 (hup τ ⟨hc, htI.1⟩)
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
      exact flow_land hF htI ht.2 hy hσ hlow ha.2 hup
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      obtain ⟨u, hu⟩ := exists_between ha.2
      obtain ⟨y', h5, -⟩ := hL.real (u := u) ⟨hlow.trans_lt hu.1, hu.2.le.trans htI.2⟩ (hu.2.trans ht.2)
      exact absurd (hup u hu) (h5 ▸ real_not_half y')
  arr t ht y hy := by
    obtain ⟨n, τ, τ', ⟨h1, hd, h2, h3, h4⟩, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).2 ht.1
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
      exact (hF.arr htI ht.2).imp id Or.inr
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inr (Or.inl (hL.lineAt htI ht.2 hy))
  go t ht y hy σ hσ := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩).1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · right
      rcases htI.1.eq_or_lt with e | e
      · subst e
        have hline := (H.prev hidx h0 hS ht.1 ht.2).2 hr y hy
        obtain ⟨h5, h6⟩ := H.flow_start hT hd h2 hr hAt h3 h4 hy hσ
        exact ⟨h5, τ', ⟨htI.2, h4.mem.2⟩, fun _ => h6, fun hacc => absurd hacc (line_not_acc H.simple ht.2.le hline)⟩
      · obtain ⟨κ, hF, -⟩ := H.flow_stage hd h2 hr hAt h3 h4
        exact hF.go hb hbv ⟨e, htI.2⟩ hy hσ
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inl (hL.go htI hy hσ)
  start y hy σ hσ := by
    obtain ⟨n, τ, τ', hS, htI⟩ := (H.cover hidx h0 hN ⟨le_rfl, hσ₀⟩).1
    obtain ⟨h1, hd, h2, h3, h4⟩ := id hS
    obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
    have e : τ = σ₀ := le_antisymm htI.1 (h0.le H.prg H.simple h3 h1)
    subst e
    by_cases hr : (runOf k v c n).state.runs k i.θ
    · obtain ⟨h5, h6⟩ := H.flow_start hT hd h2 hr hAt h3 h4 hy hσ
      exact Or.inr ⟨h5, τ', ⟨htI.2, h4.mem.2⟩, h6⟩
    · obtain ⟨s, ξ, hL⟩ := H.walk_stage hd h2 hr hAt h3 h4
      exact Or.inl (hL.go htI hy hσ)

end Run

end IGBlueprint.Lib.N47_3Fin
