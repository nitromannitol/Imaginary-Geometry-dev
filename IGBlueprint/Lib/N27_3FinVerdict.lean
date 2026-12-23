import IGBlueprint.Lib.N27_3FinView

/-!
# Node 27.3: the verdict at a contact from the reference pair in the chart

`Ref α β s s₁ t t₁ e x` states the outcome for the two arcs of the half-plane at their first contact,
when `x` is the signed height difference: the range of `x`, a crossing for `x < 0`, a common
continuation for `x = 0`, and one-sidedness for `x > 0`. `verdict_of_ref` transports it to the two
passages.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- No short common outgoing piece near the two times. -/
def NoShare (α β : ℝ → ℂ) (s t : ℝ) :=
  ∃ ε > 0, ∀ p ∈ Ioo (s - ε) (s + ε), ∀ q ∈ Ioo (t - ε) (t + ε), ∀ u ∈ Ioo p (s + ε),
    ∀ v ∈ Ioo q (t + ε), ¬ Follow α β p u q v

/-- The outcome of the reference pair at a first contact. -/
structure Ref (k : ℝ) (α β : ℝ → ℂ) (s s₁ t t₁ : ℝ) (e : Side) (x : ℝ) : Prop where
  low : -π * chi k < x
  high : x < 2 * lam k - π * chi k
  neg : x < 0 → NoShare α β s t ∧ ∃ F : Flattening, PairLift univ F.F F.L ∧
    (∃ d, Straight F.F α s d) ∧ ∃ᶠ v in 𝓝[>] t, 0 < e.sign * (F.F (β v)).im
  zero : x = 0 → ∃ u ∈ Ioc s s₁, ∃ v ∈ Ioc t t₁, Follow α β s u t v
  pos : 0 < x → NoShare α β s t ∧ ∃ F : Flattening, PairLift univ F.F F.L ∧
    (∃ d, Straight F.F α s d) ∧ ∀ᶠ v in 𝓝 t, 0 ≤ -e.sign * (F.F (β v)).im

/-- A passage with an interval of times and one injective continuous position. -/
structure Tidy (a : Passage) : Prop where
  ord : a.I.OrdConnected
  cont : ContinuousOn a.pos a.I
  inj : InjOn a.pos a.I

variable {φ : ℂ → ℂ} {ℓ : ℂ → ℂ → ℝ} {a b : Passage} {α β : ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
  {na nb : ℤ} {s₀ s s₁ t₀ t t₁ k : ℝ} {e : Side}

/-- Common pieces of the passages come from common pieces of the readings. -/
theorem follow_chart (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) {p u q v : ℝ} (hpu : Icc p u ⊆ Ioc s₀ s₁)
    (hqv : Icc q v ⊆ Ioc t₀ t₁) (h : Follow a.pos b.pos p u q v) : Follow α β p u q v := by
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  refine ⟨σ, hc, hm, rfl, rfl, fun r hr => ?_⟩
  have h1 := hqv (Follow.maps hm hr)
  have h2 := he r hr
  rw [ha.pos r (hpu hr), hb.pos _ h1] at h2
  exact hφ.inj (hb.up _ h1) (ha.up r (hpu hr)) h2

theorem follow_passage (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) {p u q v : ℝ} (hpu : Icc p u ⊆ Ioc s₀ s₁)
    (hqv : Icc q v ⊆ Ioc t₀ t₁) (h : Follow α β p u q v) : Follow a.pos b.pos p u q v := by
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  refine ⟨σ, hc, hm, rfl, rfl, fun r hr => ?_⟩
  rw [ha.pos r (hpu hr), hb.pos _ (hqv (Follow.maps hm hr)), he r hr]

theorem noCommon_of_noShare (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (hta : Tidy a)
    (htb : Tidy b) (h : NoShare α β s t) : a.noCommonNear b s t := by
  obtain ⟨ε, hε, hno⟩ := h
  obtain ⟨d, hd, hw⟩ := ha.window hs
  obtain ⟨d', hd', hw'⟩ := hb.window ht
  set δ := min (ε / 2) (min (d / 2) (d' / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h1 : δ ≤ ε / 2 := min_le_left _ _
  have h2 : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ ≤ d' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Ioo (s - δ) (s + δ), Ioo_mem_nhds (by linarith) (by linarith),
    Ioo (t - δ) (t + δ), Ioo_mem_nhds (by linarith) (by linarith), fun p hp q hq => ?_⟩
  rintro ⟨u, hu, v, hv, hpu, hqv, he⟩
  have hpI : p ∈ a.I := ha.sub (Ioo_subset_Ioc_self (hw d le_rfl ⟨by linarith [hp.1], by linarith [hp.2]⟩))
  have hqI : q ∈ b.I := hb.sub (Ioo_subset_Ioc_self (hw' d' le_rfl ⟨by linarith [hq.1], by linarith [hq.2]⟩))
  have hIa : Icc p u ⊆ a.I := hta.ord.out hpI hu
  have hIb : Icc q v ⊆ b.I := htb.ord.out hqI hv
  have hF := follow_of_piece hpu hqv (hta.cont.mono hIa) (htb.cont.mono hIb) (hta.inj.mono hIa)
    (htb.inj.mono hIb) he
  obtain ⟨u', hu', v', hv', -, -, hF'⟩ := hF.initial hpu hδ0
  refine hno p ⟨by linarith [hp.1], by linarith [hp.2]⟩ q ⟨by linarith [hq.1], by linarith [hq.2]⟩
    u' ⟨hu'.1, by linarith [hu'.2, hp.2]⟩ v' ⟨hv'.1, by linarith [hv'.2, hq.2]⟩
    (follow_chart hφ ha hb (fun r hr => ?_) (fun r hr => ?_) hF')
  · exact Ioo_subset_Ioc_self (hw d le_rfl
      ⟨by linarith [hr.1, hp.1], by linarith [hr.2, hu'.2, hp.2]⟩)
  · exact Ioo_subset_Ioc_self (hw' d' le_rfl
      ⟨by linarith [hr.1, hq.1], by linarith [hr.2, hv'.2, hq.2]⟩)

/-- On a common continuation the normalized secants of the two readings agree. -/
theorem secants_agree (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (h : Arrive α β s₀ s t₀ t e) {f : Flattening} (hf : f.straight a s) (hfs : f.fromSide e b t)
    {u v : ℝ} (hu : u ∈ Ioc s s₁) (hv : v ∈ Ioc t t₁) {σ : ℝ → ℝ} (hσc : ContinuousOn σ (Icc s u))
    (hσm : StrictMonoOn σ (Icc s u)) (hσs : σ s = t) (hσu : σ u = v)
    (hσ : ∀ r ∈ Icc s u, β (σ r) = α r) :
    ∀ p ∈ Icc s u, ∀ q ∈ Icc s u, p < q → A p q = B (σ p) (σ q) := by
  have hpi := Real.pi_pos
  obtain ⟨d₀, hd₀, hS⟩ := ha.straight hφ hs hf
  obtain ⟨hw, -, hG⟩ := hS d₀ hd₀ le_rfl
  have hwI : Icc (s - d₀) (s + d₀) ⊆ Icc s₀ s₁ := hw.trans Ioo_subset_Icc_self
  have hL := hφ.comp hf.1
  set g := f.F ∘ φ with hg
  set L := chartLift ℓ φ f with hLd
  have hgc : ContinuousOn g H := f.F.continuous.comp_continuousOn hφ.cont
  obtain ⟨m, hm⟩ := arc_const hL hG (ha.cont.mono hwI)
    (fun u hu => ha.up u (Ioo_subset_Ioc_self (hw hu)))
    ⟨ha.sec.1.mono fun q hq => ⟨hwI hq.1, hwI hq.2.1, hq.2.2⟩,
      fun q hq => ha.sec.2 q ⟨hwI hq.1, hwI hq.2.1, hq.2.2⟩⟩
  have hside : ∀ᶠ v in 𝓝[<] t, 0 ≤ -e.sign * (g (β v)).im := by
    filter_upwards [hfs.1, Ioo_mem_nhdsLT ht.1] with v hv hv'
    unfold Flattening.height at hv
    rwa [hb.pos v ⟨hv'.1, (hv'.2.trans ht.2).le⟩] at hv
  have hcor := corner h (ha.secant hs) (hb.secant ht) (U := H)
    (isOpen_H.mem_nhds (ha.up s ⟨hs.1, hs.2.le⟩)) hL hG.zero
    (by filter_upwards [Ioo_mem_nhdsLT (show s - d₀ < s by linarith)] with u hu
        exact hG.real u ⟨hu.1.le, by linarith [hu.2]⟩) hside
    (m := m) (by
      filter_upwards [Ioo_mem_nhdsLT (show s - d₀ < s by linarith)] with u hu
      exact hm u ⟨hu.1.le, by linarith [hu.2]⟩ s hG.mid hu.2)
  obtain ⟨c, hc, hcP⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht.1).1
    (inter_mem (Ioo_mem_nhdsLT ht.1) (inter_mem hside hcor))
  -- a common time shortly after the contact
  set r := min u (s + d₀) with hr
  have hsr : s < r := lt_min hu.1 (by linarith)
  have hrI : r ∈ Icc s u := ⟨hsr.le, min_le_left _ _⟩
  have hsI : s ∈ Icc s u := ⟨le_rfl, hu.1.le⟩
  have htw : t < σ r := hσs ▸ hσm hsI hrI hsr
  have hσr : ∀ x ∈ Icc t (σ r), ∃ y ∈ Icc s r, σ y = x := by
    intro x hx
    rw [← hσs] at hx
    exact intermediate_value_Icc hsr.le (hσc.mono (Icc_subset_Icc le_rfl hrI.2)) hx
  have hσt : ∀ y ∈ Icc s u, σ y ∈ Icc t t₁ := fun y hy => by
    have := Follow.maps hσm hy
    rw [hσs, hσu] at this
    exact ⟨this.1, this.2.trans hv.2⟩
  have hgfw : ∀ x ∈ Ioc t (σ r), ∃ ρ : ℝ, 0 < ρ ∧ g (β x) = (ρ : ℂ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hσr x ⟨hx.1.le, hx.2⟩
    have hyu : y ∈ Icc s u := ⟨hy.1, hy.2.trans hrI.2⟩
    have hsy : s < y := by
      rcases hy.1.eq_or_lt with h1 | h1
      · rw [← h1, hσs] at hx; exact absurd hx.1 (lt_irrefl _)
      · exact h1
    rw [hσ y hyu]
    exact hG.forward ⟨by linarith, hy.2.trans (min_le_right _ _)⟩ hsy
  -- the secants of `β` around the contact
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc c t ∧ q.2 ∈ Icc t (σ r) ∧ q.1 < q.2}
  have hKconv : Convex ℝ K := by
    intro p hp q hq x y hx hy hxy
    refine ⟨convex_Ioc _ _ hp.1 hq.1 hx hy hxy, convex_Icc _ _ hp.2.1 hq.2.1 hx hy hxy, ?_⟩
    have h1 := hp.2.2
    have h2 := hq.2.2
    show x * p.1 + y * q.1 < x * p.2 + y * q.2
    rcases hx.eq_or_lt with rfl | hx'
    · have : y = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h2.le hy]
  have hct : ∀ x ∈ Ioc c t, x ∈ Ioc t₀ t₁ := fun x hx => by
    rcases hx.2.lt_or_eq with h1 | rfl
    · have := (hcP ⟨hx.1, h1⟩).1; exact ⟨this.1, this.2.le.trans ht.2.le⟩
    · exact ⟨ht.1, ht.2.le⟩
  have hct' : ∀ x ∈ Icc t (σ r), x ∈ Ioc t₀ t₁ := fun x hx =>
    ⟨ht.1.trans_le hx.1, hx.2.trans (hσt r hrI).2⟩
  have hne : ∀ q ∈ K, β q.1 ≠ β q.2 := fun q hq he => hq.2.2.ne
    (hb.inj (Ioc_subset_Icc_self (hct _ hq.1)) (Ioc_subset_Icc_self (hct' _ hq.2.1)) he)
  let G : ℝ × ℝ → ℝ := fun q => B q.1 q.2 + L (β q.1) (β q.2)
  have hGc : ContinuousOn G K := by
    refine (hb.sec.1.mono fun q hq => ⟨Ioc_subset_Icc_self (hct _ hq.1),
      Ioc_subset_Icc_self (hct' _ hq.2.1), hq.2.2⟩).add
      (hL.1.comp (f := fun q : ℝ × ℝ => (β q.1, β q.2)) ?_ fun q hq =>
        ⟨hb.up _ (hct _ hq.1), hb.up _ (hct' _ hq.2.1), hne q hq⟩)
    exact (hb.cont.comp continuousOn_fst fun q hq => Ioc_subset_Icc_self (hct _ hq.1)).prodMk
      (hb.cont.comp continuousOn_snd fun q hq => Ioc_subset_Icc_self (hct' _ hq.2.1))
  have hGa : ∀ q ∈ K, ArgOf (G q) (g (β q.2) - g (β q.1)) := fun q hq =>
    pairLift_add hL (hb.up _ (hct _ hq.1)) (hb.up _ (hct' _ hq.2.1))
      (hb.sec.2 q ⟨Ioc_subset_Icc_self (hct _ hq.1), Ioc_subset_Icc_self (hct' _ hq.2.1), hq.2.2⟩)
  have hgt : g (β t) = 0 := by rw [← h.meet]; exact hG.zero
  have hGi : ∀ q ∈ K, 0 ≤ e.sign * (g (β q.2) - g (β q.1)).im := by
    intro q hq
    have h1 : (g (β q.2)).im = 0 := by
      rcases hq.2.1.1.eq_or_lt with h1 | h1
      · rw [← h1, hgt]; rfl
      · obtain ⟨ρ, -, he⟩ := hgfw _ ⟨h1, hq.2.1.2⟩
        rw [he]; exact Complex.ofReal_im _
    have h2 : 0 ≤ -e.sign * (g (β q.1)).im := by
      rcases hq.1.2.lt_or_eq with h2 | h2
      · exact (hcP ⟨hq.1.1, h2⟩).2.1
      · rw [h2, hgt]; simp
    rw [Complex.sub_im, h1]; linarith
  have hc' : c < t := hc
  have hv₀ : (c + t) / 2 ∈ Ioo c t := ⟨by linarith, by linarith⟩
  have hq₀ : (((c + t) / 2, t) : ℝ × ℝ) ∈ K := ⟨⟨hv₀.1, hv₀.2.le⟩, ⟨le_rfl, htw.le⟩, hv₀.2⟩
  have hG₀ : G ((c + t) / 2, t) = Flattening.halfArg e (-g (β ((c + t) / 2))) + m * fullTurn :=
    (hcP hv₀).2.2
  have hq₁ : ((t, σ r) : ℝ × ℝ) ∈ K := ⟨⟨hc', le_rfl⟩, ⟨htw.le, le_rfl⟩, htw⟩
  obtain ⟨ρ, hρ, hρe⟩ := hgfw (σ r) ⟨htw, le_rfl⟩
  have hside₀ : 0 ≤ -e.sign * (g (β ((c + t) / 2))).im := (hcP hv₀).2.1
  have hG₁ : G (t, σ r) = m * fullTurn := by
    have h1 := hGa _ hq₁
    simp only [hgt, hρe, sub_zero] at h1
    have h2 := argOf_add_turn (argOf_of_pos hρ) m
    rw [zero_add] at h2
    cases e with
    | left =>
      rw [sign_left] at hside₀
      have h3 := window_const hKconv.isPreconnected hGc (c := -π) (fun q hq => winN (hGa q hq) (by
        have := hGi q hq; rw [sign_left] at this; linarith)) hq₀ (j₀ := m) (by
          rw [hG₀, add_sub_cancel_right]
          have h4 : 0 ≤ (star (-g (β ((c + t) / 2)))).im := by simp; linarith
          have h5 := Complex.arg_nonneg_iff.2 h4
          have h6 := Complex.arg_le_pi (star (-g (β ((c + t) / 2))))
          constructor
          · show _ ≤ -(star (-g (β ((c + t) / 2)))).arg; linarith
          · show -(star (-g (β ((c + t) / 2)))).arg ≤ _; linarith) _ hq₁
      exact eq_of_window (c := -π + m * fullTurn) h1 h2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
        ⟨by linarith, by linarith⟩
    | right =>
      rw [sign_right] at hside₀
      have h3 := window_const hKconv.isPreconnected hGc (c := 0) (fun q hq => winP (hGa q hq) (by
        have := hGi q hq; rw [sign_right] at this; linarith)) hq₀ (j₀ := m) (by
          rw [hG₀, add_sub_cancel_right]
          have h4 : 0 ≤ (-g (β ((c + t) / 2))).im := by simp; linarith
          have h5 := Complex.arg_nonneg_iff.2 h4
          have h6 := Complex.arg_le_pi (-g (β ((c + t) / 2)))
          constructor
          · show _ ≤ (-g (β ((c + t) / 2))).arg; linarith
          · show (-g (β ((c + t) / 2))).arg ≤ _; linarith) _ hq₁
      exact eq_of_window (c := m * fullTurn) h1 h2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
        ⟨by linarith, by linarith⟩
  have hbase : A s r = B (σ s) (σ r) := by
    have h1 := hm s hG.mid r ⟨by linarith, min_le_right _ _⟩ hsr
    have h2 : G (t, σ r) = B t (σ r) + L (α s) (α r) := by
      show B t (σ r) + L (β t) (β (σ r)) = _
      rw [hσ r hrI, h.meet]
    rw [hσs]
    linarith
  have hsub : Icc s u ⊆ Icc s₀ s₁ := Icc_subset_Icc hs.1.le hu.2
  have hsub' : ∀ y ∈ Icc s u, σ y ∈ Icc t₀ t₁ := fun y hy =>
    Icc_subset_Icc ht.1.le le_rfl (hσt y hy)
  intro p hp q hq hpq
  have h1 := N29_1.connected_turn_constant (triangle_preconnected (Icc s u) (convex_Icc _ _))
    (d := fun q => A q.1 q.2 - B (σ q.1) (σ q.2))
    ((ha.sec.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩).sub
      (hb.sec.1.comp (f := fun q : ℝ × ℝ => (σ q.1, σ q.2))
        ((hσc.comp continuousOn_fst fun q hq => hq.1).prodMk
          (hσc.comp continuousOn_snd fun q hq => hq.2.1))
        fun q hq => ⟨hsub' _ hq.1, hsub' _ hq.2.1, hσm hq.1 hq.2.1 hq.2.2⟩))
    (fun q hq => argOf_diff (ha.sec.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩) (by
      have h2 := hb.sec.2 (σ q.1, σ q.2) ⟨hsub' _ hq.1, hsub' _ hq.2.1, hσm hq.1 hq.2.1 hq.2.2⟩
      simp only [hσ _ hq.1, hσ _ hq.2.1] at h2
      exact h2))
    (x := (p, q)) (y := (s, r)) ⟨hp, hq, hpq⟩ ⟨hsI, hrI, hsr⟩
  simp only [hbase, sub_self] at h1
  linarith

end IGBlueprint.Lib.N27_3Fin
