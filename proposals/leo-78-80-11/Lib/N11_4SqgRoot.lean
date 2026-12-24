import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4SdcDep
import IGBlueprint.Lib.N11_4ScwRea

/-! # Node 11.4, the middle of a walk: `GateStep` from the parts of `N11_4SqgDefs` -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

theorem RefGate.mono {N C : Set Sph} {a b : Curve} {δ δ' : ℝ} {g : ℂ → Sph} (h : RefGate N C a b δ g) (hd : δ' ≤ δ) : RefGate N C a b δ' g := by
  obtain ⟨N', C', h1, h2, h3, h⟩ := h
  obtain ⟨e, he, k1, k2⟩ := h.conf
  exact ⟨N', C', h1, h2, h3, h.cont, h.inj, h.inside, h.rails, e, ⟨(min_le_min_right 1 hd).trans he.1, he.2⟩, k1, hd.trans k2⟩

variable {A : Scheme}

theorem Fit.wide {Φ : Strand A} {δ H H' : ℝ} {z : Pt} {j : Fin 3} {g : ℂ → Sph} (h : Fit Φ δ H z j g) (hH : H ≤ H') : Fit Φ δ H' z j g :=
  ⟨h.cuts, fun p hp => (h.near p hp).trans hH, h.win, h.rails, h.off⟩

theorem Site.wide' {Φ : Strand A} {H H' : ℝ} {z : Pt} {j : Fin 3} {N C : Set Sph} {a b : Curve} (h : Site Φ H z j N C a b) (hH : H ≤ H') :
    Site Φ H' z j N C a b :=
  ⟨h.pair, h.arc₁, h.arc₂, h.meet, h.rail₁, h.rail₂, h.cover, h.launch, h.goal, h.marks, h.strokes,
    fun p hp hn => ⟨(h.near p hp hn).1.trans hH, (h.near p hp hn).2⟩, h.wide, h.recs, h.order⟩

theorem const_finish (q : Sph) : (Curve.const q).finish = q := by
  have h3 : (Curve.const q).finish ∈ (Curve.const q).trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  rwa [DefectA06.trace_const] at h3

theorem ok_le {Φ : Strand A} {D D' : ℝ} (hD : D ≤ D') (h : Φ.OK D') : Φ.OK D := ⟨hD.trans h.deep, h.compat, h.clear, h.ne, h.tied₀, h.tied₁⟩

/-- The site for a larger pair. -/
theorem Site.mono {Φ : Strand A} {H : ℝ} {z : Pt} {j : Fin 3} {N C N' C' : Set Sph} {a b : Curve} (h : Site Φ H z j N C a b) (hP : Pair N' C')
    (hN : N ⊆ N') (hC : C ⊆ C') : Site Φ H z j N' C' a b := by
  have hU : N ∪ C ⊆ N' ∪ C' := union_subset_union hN hC
  have hd : ∀ T : Set Sph, T \ (N' ∪ C') ⊆ T \ (N ∪ C) := fun T => diff_subset_diff_right hU
  refine ⟨hP, ⟨h.arc₁.simple, h.arc₁.sub, hN h.arc₁.start, hC h.arc₁.finish⟩, ⟨h.arc₂.simple, h.arc₂.sub, hN h.arc₂.start, hC h.arc₂.finish⟩,
    h.meet.trans hC, (image_mono (hd _)).trans h.rail₁, (image_mono (hd _)).trans h.rail₂, h.cover.trans (image_mono ?_), image_mono hC h.launch,
    ?_, fun v hv k => h.marks v hv (image_mono (hd _) k), fun σ hσ => (h.strokes σ hσ).trans (image_mono hC),
    fun p hp hn => h.near p hp fun k => hn (image_mono hU k), fun p hp hn => image_mono hC (h.wide p hp hn),
    fun hi q hq => h.recs hi q (image_mono (hd _) hq), ?_⟩
  · exact union_subset_union (union_subset_union hU Subset.rfl) Subset.rfl
  · refine image_mono ?_ h.goal
    split_ifs
    · exact hN
    · exact hC
  · obtain ⟨s₁, s₂, ρ₁, ρ₂, h1, h2, h3, D, d1, d2, d3, d4⟩ := h.order
    refine ⟨s₁, s₂, ρ₁, ρ₂, hN h1, hN h2, ?_, D, d1, d2, d3.trans (image_mono hC), d4⟩
    split_ifs at h3 ⊢
    · exact ⟨h3.1, h3.2.1, fun r hr => image_mono hN (h3.2.2.1 r hr), fun r hr => image_mono hN (h3.2.2.2 r hr)⟩
    · exact ⟨h3.1, h3.2.1, h3.2.2.1, fun r hr hr' => image_mono hN (h3.2.2.2 r hr hr')⟩

theorem Held.mono {Φ : Strand A} {z : Pt} {N C N' C' : Set Sph} {a b : Curve} (h : Held Φ z N C a b) (hN : N ⊆ N') (hC : C ⊆ C') : Held Φ z N' C' a b :=
  ⟨h.path.trans (image_mono (union_subset_union (union_subset_union hN hC) Subset.rfl)), h.line, image_mono hC h.launch,
    fun p hp hn => h.near p hp fun k => hn (image_mono (union_subset_union hN hC) k), h.goal⟩

theorem Setup.mono {N C N' C' : Set Sph} {K₁ K₂ : Set Curve} (h : Setup N C K₁ K₂) (hP : Pair N' C') (hN : N ⊆ N') (hC : C ⊆ C') : Setup N' C' K₁ K₂ :=
  ⟨hP, h.lies.imp fun _ hR p hp hn => hR p hp fun k => hn (union_subset_union hN hC k), h.comp₁, h.comp₂, h.mem₁, h.mem₂,
    fun c hc c' hc' => (h.meet c hc c' hc').trans hC⟩

theorem ends_ne (i : Bool) : (endA i).sign = -(endB i).sign := by cases i <;> simp [endA, endB, End.sign]

theorem turn_level (e : End) (p : Sph) : level (e.turn p) = -e.sign * level p := by
  cases e
  · simp [End.turn, End.sign]
  · show level (exchange p) = -1 * level p
    rw [neg_one_mul]
    by_cases h0 : p = pt 0
    · subst h0
      rw [N7_1C.exchange_zero]
      simp [level, value, pole, pt]
    · by_cases h1 : p = pole
      · subst h1
        rw [N7_1C.exchange_pole]
        simp [level, value, pole, pt]
      · exact N10_8Fin.level_exch h0 h1

/-- A point at a bounded distance from the height of one end is far from the other end. -/
theorem not_near {e e' : End} {h H r : ℝ} (he : e.sign = -e'.sign) {p : Sph} (hp : |level p - e.sign * h| ≤ H) (h1 : H < h) (hr : H < h + r) :
    p ∉ e'.near r := by
  intro hn
  obtain ⟨a1, a2⟩ := abs_le.1 hp
  have hl := turn_level e' p
  have h2 : level (e'.turn p) ≤ max 0 (-r) := by
    rcases hn with h0 | ⟨-, h2⟩
    · rw [h0]
      simp [level, value, pt]
    · exact h2.le.trans (le_max_right _ _)
  rw [hl] at h2
  have h3 : max 0 (-r) < h - H := max_lt (by linarith) (by linarith)
  cases e <;> cases e' <;> simp only [End.sign] at he h2 a1 a2 <;> linarith

/-- The sets, the arcs and the constants of both ends in one family. -/
theorem sets_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hw : WindowStep) (h1 : SetStepA Adm i k p) (h2 : SetStepB Adm i k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N C : Fin 3 → Set Sph) (K₁ K₂ : Fin 3 → Set Curve) (H Dm : ℝ),
      closure half \ (N 0 ∪ C 0) ⊆ N 1 ∪ C 1 ∧ (∀ j, Setup (N j) (C j) (K₁ j) (K₂ j)) ∧ ∀ (Cp : Copy A) (D D₀ D₁ : ℝ),
        let Φ : Strand A := ⟨k, p, L, i, s, Cp, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∃ F G : Fin 3 → Key × Key → Curve, (∀ j, Measurable (F j) ∧ Measurable (G j)) ∧ (∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z →
            Ini (K₁ j) (F j (key Φ z)) ∧ Ini (K₂ j) (G j (key Φ z)) ∧ Site Φ H z j (N j) (C j) (F j (key Φ z)) (G j (key Φ z))) ∧
          (∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → ∀ j, Act j z → Act j z' →
            F j (key Φ z) = F j (key Φ z') ∧ G j (key Φ z) = G j (key Φ z')) ∧
          ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u →
            Held Φ z (N 0) (C 0) (F 0 (key Φ z)) (G 0 (key Φ z)) ∧ z.u.1.finish ∈ wnd Φ Φ.a := by
  filter_upwards [h1, h2] with L u₁ u₂ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨N, C, K₁, K₂, H, Dm, w1, w2⟩ := u₁ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨N', C', K₁', K₂', H', Dm', v1, v4⟩ := u₂ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨X₀, Y₀, X₁, Y₁, P₀, P₁, n₀, c₀, n₁, c₁, hsep⟩ := hw N C (w1 0 (by decide)).pair
  let M : Fin 3 → Set Sph := fun j => if j = 2 then N' else if j = 0 then X₀ else X₁
  let E : Fin 3 → Set Sph := fun j => if j = 2 then C' else if j = 0 then Y₀ else Y₁
  have key : ∀ j : Fin 3, j ≠ 2 → Pair (M j) (E j) ∧ N ⊆ M j ∧ C ⊆ E j := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      exact ⟨P₀, n₀, c₀⟩
    · have h1 : j = 1 := by omega
      subst h1
      exact ⟨P₁, n₁, c₁⟩
  refine ⟨M, E, fun j => if j = 2 then K₁' else K₁ j, fun j => if j = 2 then K₂' else K₂ j, max H H', max Dm Dm', hsep, fun j => ?_, fun Cp D D₀ D₁ => ?_⟩
  · by_cases hj : j = 2
    · subst hj
      exact v1
    · simp only [hj, ite_false]
      obtain ⟨k1, k2, k3⟩ := key j hj
      exact (w1 j hj).mono k1 k2 k3
  · intro Φ ok
    obtain ⟨F, G, x0, x1, x2, x3⟩ := w2 Cp D D₀ D₁ (ok_le (le_max_left _ _) ok)
    obtain ⟨F', G', y3, y4, y1, y2⟩ := v4 Cp D D₀ D₁ (ok_le (le_max_right _ _) ok)
    refine ⟨fun j => if j = 2 then F' else F j, fun j => if j = 2 then G' else G j, fun j => ?_, fun z hz j ha => ?_, fun z z' hz hz' he j ha ha' => ?_, fun z hz hm hb => ⟨(x3 z hz hm hb).1.mono n₀ c₀, (x3 z hz hm hb).2⟩⟩
    · by_cases hj : j = 2
      · subst hj
        exact ⟨y3, y4⟩
      · simp only [hj, ite_false]
        exact x0 j
    · by_cases hj : j = 2
      · subst hj
        obtain ⟨q1, q2, q3⟩ := y1 z hz
        exact ⟨q1, q2, q3.wide' (le_max_right _ _)⟩
      · simp only [hj, ite_false]
        obtain ⟨q1, q2, q3⟩ := x1 z hz j hj ha
        obtain ⟨k1, k2, k3⟩ := key j hj
        exact ⟨q1, q2, (q3.mono k1 k2 k3).wide' (le_max_left _ _)⟩
    · by_cases hj : j = 2
      · subst hj
        exact y2 z z' hz hz' he
      · simp only [hj, ite_false]
        exact x2 z z' hz hz' he j hj ha ha'

/-- **The three gates of one copy**: the clauses of `Gates`, and that the rails lie on the parts which the records see. -/
structure Placed (Φ : Strand A) (N₀ : ℕ) (B₀ δ H : ℝ) (g : Fin 3 → Key × Key → ℂ → Sph) : Prop where
  meas : ∀ j, Measurable fun p : (Key × Key) × ℂ => g j p.1 p.2
  fit : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → Fit Φ δ H z j (g j (key Φ z))
  apart : ∀ z, Rdy Φ N₀ B₀ z → ∀ j j', Act j z → Act j' z → j ≠ j' → Apart z.d (g j (key Φ z)) (g j' (key Φ z))
  sealed : ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → Disjoint z.d.region (g 0 (key Φ z) '' long)
  moved : ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → z.m ≠ Curve.const z.u.1.finish
  way : ∃ o : Fin 3 → Bool, ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z →
    (∀ p ∈ long, p.im = (if o j then 0 else 1) → g j (key Φ z) p ∈ bk₁ Φ j z) ∧ ∀ p ∈ long, p.im = (if o j then 1 else 0) → g j (key Φ z) p ∈ bk₂ Φ j z
  recs : ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → ∀ j, Act j z → ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → Known Φ z (g j (key Φ z) p)
  known : ∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → ∀ j, Act j z → Act j z' → EqOn (g j (key Φ z)) (g j (key Φ z')) long

theorem Str.on {N C : Set Sph} {a : Curve} {s₀ s₁ s : ℝ} (h : Str N C a s₀ s₁) (hs : s ∈ Ioo s₀ s₁) : a.run s ∈ a.trace \ (N ∪ C) :=
  ⟨⟨s, ⟨h.lo.trans hs.1.le, hs.2.le.trans h.hi⟩, rfl⟩, h.off s hs⟩

/-- The rails lie on the two arcs, off `N` and `C`. -/
theorem Rails.on {N C : Set Sph} {a b : Curve} {g : ℂ → Sph} (h : Rails N C a b g) {p : ℂ} (hp : p ∈ long) (h0 : p.im = 0 ∨ p.im = 1) :
    g p ∈ (a.trace ∪ b.trace) \ (N ∪ C) := by
  obtain ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, -, m1, e1, -, m2, e2⟩ := h
  have hr : p.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 hp.1
  rcases h0 with h0 | h0
  · have : p = ⟨p.re, 0⟩ := Complex.ext rfl h0
    rw [this, e1 _ hr]
    have := h1.on (m1 hr)
    exact ⟨Or.inl this.1, this.2⟩
  · have : p = ⟨p.re, 1⟩ := Complex.ext rfl h0
    rw [this, e2 _ hr]
    have := h2.on (m2 hr)
    exact ⟨Or.inr this.1, this.2⟩

theorem RefGate.on {N C : Set Sph} {a b : Curve} {δ : ℝ} {g : ℂ → Sph} (h : RefGate N C a b δ g) {p : ℂ} (hp : p ∈ long) (h0 : p.im = 0 ∨ p.im = 1) :
    g p ∈ (a.trace ∪ b.trace) \ (N ∪ C) := by
  obtain ⟨N', C', -, h2, h3, h⟩ := h
  have key : g p ∈ (a.trace ∪ b.trace) \ (N' ∪ C') := h.rails.on hp h0
  exact ⟨key.1, fun q => key.2 (union_subset_union h2 h3 q)⟩

theorem lft_rgt (o : Bool) (a b : Curve) : (lft o a b).trace ∪ (rgt o a b).trace = a.trace ∪ b.trace := by
  cases o
  · exact union_comm _ _
  · rfl

theorem Setup.swap {N C : Set Sph} {K₁ K₂ : Set Curve} (h : Setup N C K₁ K₂) (o : Bool) : Setup N C (if o then K₁ else K₂) (if o then K₂ else K₁) := by
  cases o
  · exact ⟨h.pair, h.lies, h.comp₂, h.comp₁, h.mem₂, h.mem₁, fun c hc c' hc' => by rw [inter_comm]; exact h.meet c' hc' c hc⟩
  · exact h

theorem up_zero (Φ : Strand A) (e : End) : up Φ e (pt 0) = pt 0 := dilationHomeo_zero (Real.exp_pos _).ne'

theorem up_cont (Φ : Strand A) (e : End) : Continuous (up Φ e) := N17_2Rev.continuous_dilation (Real.exp_pos _)

/-- The path does not come to the goal (`N11_4Ssa.aim`). -/
theorem goal_off {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} (b₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (b₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) {Dm : ℝ} (hD : 80 * Φ.L ≤ Dm)
    (ok : Φ.OK Dm) (h : Ready Φ N₀ B₀ z) : z.d.goal ∉ z.P.trace := by
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := fun e => by
    have key : ∀ {e : End} {J : Junction}, Based Φ.p Φ.L A e J → (A e).valid Φ.p e Φ.L := fun {e J} B => by
      have := B.ok.valid
      rwa [B.lab, B.prof, B.at_, B.len] at this
    rcases N11_4Sdj.end_cases Φ.i e with k | k
    · subst k; exact key b₀
    · subst k; exact key b₁
  rw [h.goal]
  exact fun k => N11_4Ssa.aim (N11_4Sdc.geo_of hv b₀ b₁ hD ok) b₀ h (P_sub k)

/-- **The gates exist.** -/
theorem placed_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (h0 : RefStep) (hw : WindowStep) (h1 : SetStepA Adm i k p) (h2 : SetStepB Adm i k p)
    (h3 : CrossStep) (h4 : FitStep) (h5 : ApartStep) (h6 : SealStep) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ δ H Dm : ℝ, 0 < δ ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ g, Placed Φ N₀ B₀ δ H g := by
  filter_upwards [sets_of hw h1 h2, eventually_gt_atTop 0] with L u₁ hL A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨N, C, K₁, K₂, H, Dm, eN, w1, w2⟩ := u₁ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  choose δ' g' d' m' r' f' using fun q : Fin 3 × Bool => h0 (N q.1) (C q.1) _ _ ((w1 q.1).swap q.2)
  obtain ⟨δ, hd, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ δ' q := by
    obtain ⟨q, hq⟩ := Finite.exists_min δ'
    exact ⟨δ' q, d' q, hq⟩
  refine ⟨δ, H, max Dm (max H 0 + 80 * L + 1), hd, fun Cp D D₀ D₁ => ?_⟩
  intro Φ ok
  obtain ⟨F, G, x0, x1, x2, x3⟩ := w2 Cp D D₀ D₁ (ok_le (le_max_left _ _) ok)
  have hD : max H 0 + 80 * L + 1 ≤ D := (le_max_right _ _).trans ok.deep
  have hH := le_max_left H 0
  have hH0 := le_max_right H 0
  have dp : ∀ e, D ≤ Φ.h e := fun e => (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)).trans (le_max_left _ _)
  set γ : Fin 3 → Key × Key → ℂ → Sph := fun j κ => g' (j, orient Φ j) (lft (orient Φ j) (F j κ) (G j κ), rgt (orient Φ j) (F j κ) (G j κ)) with hγ
  have gate : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z →
      RefGate (N j) (C j) (lft (orient Φ j) (F j (key Φ z)) (G j (key Φ z))) (rgt (orient Φ j) (F j (key Φ z)) (G j (key Φ z))) δ (γ j (key Φ z)) :=
    fun z hz j ha => by
      obtain ⟨q1, q2, q3⟩ := x1 z hz j ha
      refine (f' (j, orient Φ j) _ _ ?_ ?_ (h3 Φ N₀ B₀ H z j _ _ _ _ hz ha q3)).mono (hle _)
      · cases orient Φ j
        · exact q2
        · exact q1
      · cases orient Φ j
        · exact q1
        · exact q2
  have fit := fun z hz j ha => h4 Φ N₀ B₀ H δ z j _ _ _ _ _ hz ha (x1 z hz j ha).2.2
    (goal_off (Φ := Φ) b₀ b₁ (Dm := max Dm (max H 0 + 80 * L + 1)) (le_trans (by show 80 * L ≤ _; linarith) (le_max_right _ _)) ok hz.1) hd (gate z hz j ha)
  have ends : ∀ z, Rdy Φ N₀ B₀ z → ∀ j j' (e e' : End), gEnd Φ j = e → gEnd Φ j' = e' → e.sign = -e'.sign → Act j z → Act j' z →
      closure half \ up Φ e '' (N j ∪ C j) ⊆ up Φ e' '' C j' := by
    rintro z hz j j' _ _ rfl rfl hs ha ha' q ⟨hq, hn⟩
    have a1 := ((x1 z hz j ha).2.2.near q hq hn).1
    refine (x1 z hz j' ha').2.2.wide q hq (not_near hs a1 ?_ ?_)
    · linarith [dp (gEnd Φ j)]
    · have := dp (gEnd Φ j)
      have := dp (gEnd Φ j')
      show H < _ + (_ - 6 * L)
      linarith
  have apart : ∀ z, Rdy Φ N₀ B₀ z → ∀ j j', Act j z → Act j' z → j < j' →
      Apart z.d (up Φ (gEnd Φ j) ∘ γ j (key Φ z)) (up Φ (gEnd Φ j') ∘ γ j' (key Φ z)) := by
    intro z hz j j' ha ha' hlt
    refine h5 Φ N₀ B₀ H H δ z j j' _ _ _ _ _ _ _ _ _ _ hz ha ha' hlt (x1 z hz j ha).2.2 (x1 z hz j' ha').2.2 hd (gate z hz j ha) (gate z hz j' ha')
      (fit z hz j ha).1 (fit z hz j' ha').1 ?_
    by_cases hj : j' = 2
    · subst hj
      have hj2 : j ≠ 2 := hlt.ne
      have e1 : gEnd Φ j = Φ.a := ite_eq_right hj2
      have e2 : gEnd Φ 2 = Φ.b := ite_eq_left rfl
      have hs : (Φ.a).sign = -(Φ.b).sign := ends_ne i
      exact Or.inl ⟨rfl, ends z hz j 2 _ _ e1 e2 hs ha ha', ends z hz 2 j _ _ e2 e1 (by rw [hs, neg_neg]) ha' ha⟩
    · have h1' : j' = 1 := by omega
      have h0' : j = 0 := by omega
      subst h1' h0'
      exact Or.inr ⟨rfl, eN⟩
  refine ⟨fun j κ => up Φ (gEnd Φ j) ∘ γ j κ, ?_, ?_, ?_, ?_, ?_, ⟨orient Φ, ?_⟩, ?_, ?_⟩
  · intro j
    refine (up_cont Φ _).measurable.comp ((m' (j, orient Φ j)).comp (Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd))
    · cases orient Φ j
      · exact (x0 j).2.comp measurable_fst
      · exact (x0 j).1.comp measurable_fst
    · cases orient Φ j
      · exact (x0 j).1.comp measurable_fst
      · exact (x0 j).2.comp measurable_fst
  · exact fun z hz j ha => (fit z hz j ha).1
  · intro z hz j j' ha ha' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact apart z hz j j' ha ha' h
    · exact (apart z hz j' j ha' ha h).symm
  · intro z hz hm hb
    have hh := (x3 z hz hm hb).1
    rcases r' (0, orient Φ 0) (lft (orient Φ 0) (F 0 (key Φ z)) (G 0 (key Φ z))) (rgt (orient Φ 0) (F 0 (key Φ z)) (G 0 (key Φ z))) with h | h
    · exact h6 Φ N₀ B₀ δ z _ _ _ _ _ hz hm hb (w1 0).pair hh (h.mono (hle _))
    · rw [disjoint_left]
      rintro _ hr ⟨q, -, rfl⟩
      have : (up Φ (gEnd Φ 0) ∘ γ 0 (key Φ z)) q = pt 0 := by
        show up Φ _ (g' _ _ q) = _
        rw [h q, up_zero]
      rw [this] at hr
      obtain ⟨w, -, hw⟩ := hz.1.region
      rw [hw] at hr
      exact N15_1.pt_notMem_half (z := 0) rfl (connectedComponentIn_subset _ _ hr).1
  · intro z hz hm hb he
    have hh := (x3 z hz hm hb).2
    cases hμ : z.μ with
    | fresh => exact hm hμ
    | idle => exact (hz.1.idle hμ).1 hb
    | launch =>
      have := (hz.1.launch hμ).2.2.1
      rw [he, const_finish] at this
      exact this (Or.inl hh)
  · exact fun z hz j ha => (fit z hz j ha).2
  · intro z hz hi j ha q hq h01
    exact (x1 z hz j ha).2.2.recs hi _ ⟨_, lft_rgt (orient Φ j) _ _ ▸ (gate z hz j ha).on hq h01, rfl⟩
  · intro z z' hz hz' he j ha ha' q _
    obtain ⟨e1, e2⟩ := x2 z z' hz hz' he j ha ha'
    have e : γ j (key Φ z) = γ j (key Φ z') := by
      show g' _ (lft _ _ _, rgt _ _ _) = g' _ (lft _ _ _, rgt _ _ _)
      rw [e1, e2]
    exact congrArg (up Φ _) (congrFun e q)

end IGBlueprint.Lib.N11_4Sqg
