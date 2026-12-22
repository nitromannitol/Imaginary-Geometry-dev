import IGBlueprint.Lib.N27_5FinAsm

/-!
# Node 27.5: short helpers from their paths and from the readings of the heights

`HeightRead k`: the field near a fresh arc of a ray determines the heights of this arc. `HelpP`: short helpers
as paths, without a statement on heights. `help_of_path`: with the reading of the heights a helper which follows
the path of the receiver follows it with the same heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The passage `b`, read at the increasing time `σ`, runs through the arc of `a` on `[s, v]`. -/
structure Foll (a b : Passage) (s v : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s v)
  mono : StrictMonoOn σ (Icc s v)
  pos : ∀ t ∈ Icc s v, b.pos (σ t) = a.pos t

/-- **Readings of the heights.** One relation `Rd O h a α β` between a field in a window, a passage and a time
interval holds almost surely for the field and the passage of a ray on a sheet, and two passages which have it
with the same field and which run through one fresh arc have the same heights on this arc. -/
def HeightRead (k : ℝ) : Prop :=
  ∃ Rd : (O : Window) → Fld O → Passage → ℝ → ℝ → Prop,
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
      (γ : Ω → Ray) (O : Window) (l : Sheet), IsProbabilityMeasure P → OnSheet P k b p θ h γ O l →
      ∀ᵐ x ∂P, ∀ (m : ℤ) (α β : ℝ), let a := Passage.fromRay b.U l.z (γ x) p θ m
        α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ points O → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
          Rd O (l.field O p (h x)) a α β) ∧
    ∀ (O : Window) (h : Fld O) (a b : Passage) (α β α' β' s v : ℝ) (σ : ℝ → ℝ), IsPath a → IsPath b →
      Rd O h a α β → Rd O h b α' β' → α < s → s < v → v < β → α' < σ s → σ v < β' → Foll a b s v σ →
      (∀ t ∈ Icc s v, a.fresh t) → (∀ t ∈ Icc s v, b.fresh (σ t)) →
        ∃ᶠ z in 𝓝 (s, s), z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧
          hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)

/-- **Short helpers as paths**: as `Help`, without a statement on heights. -/
def HelpP (a : Passage) (c : ℕ → Passage) (α β : ℝ) : Prop :=
  ∀ r u v, α < r → v < β → r < u → u < v → a.freshInterval r v → ∀ O ∈ 𝓝 (a.pos r), ∃ i, ∃ s ∈ Ioo r u, ∃ σ,
    Foll a (c i) s v σ ∧ (c i).earlier (σ s) ⊆ O ∧ (c i).freshInterval (σ s) (σ v) ∧
      Disjoint ((c i).pos '' ((c i).I ∩ Iio (σ s))) (a.earlier v)

variable {a b : Passage} {k s u v x : ℝ} {σ : ℝ → ℝ}

theorem Foll.sub (h : Foll a b s v σ) {s' v' : ℝ} (hs : s ≤ s') (hv : v' ≤ v) : Foll a b s' v' σ :=
  ⟨h.cont.mono (Icc_subset_Icc hs hv), h.mono.mono (Icc_subset_Icc hs hv),
    fun t ht => h.pos t (Icc_subset_Icc hs hv ht)⟩

/-- **Equal heights near one visit give equal heights along the arc.** -/
theorem Foll.track (h : Foll a b s v σ) (hsv : s < v) (ha : ∀ t ∈ Icc s v, a.localArc t)
    (hb : ∀ t ∈ Icc s v, b.localArc (σ t)) (hx : x ∈ Icc s v)
    (h0 : ∃ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧
      hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)) : Track a b k s v σ := by
  let Q : ℝ → Prop := fun y => ∀ᶠ z in 𝓝 (y, y), z.1 ∈ Icc s v → z.2 ∈ Icc s v → z.1 < z.2 →
    hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)
  have hQo : IsOpen {y | Q y} := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have h1 : Tendsto (fun y : ℝ => (y, y)) (𝓝 y) (𝓝 (y, y)) := (continuous_id.prodMk continuous_id).tendsto y
    exact h1.eventually (eventually_eventually_nhds.2 hy)
  have near : ∀ y ∈ Icc s v, (∃ᶠ z in 𝓝 (y, y), z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧
      hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)) → Q y := fun y hy hy' =>
    hgt_near (ha y hy) (hb y hy) h.cont h.mono h.pos hy hy'
  have hfr : ∀ y ∈ Icc s v, Q y → ∀ N ∈ 𝓝 (y, y), ∃ z ∈ N, z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧
      hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2) := by
    intro y hy hQy N hN
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hQy)
    set δ := min (ε / 2) ((v - s) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    have h2 : δ ≤ (v - s) / 2 := min_le_right _ _
    have key : ∀ z : ℝ × ℝ, |z.1 - y| ≤ δ → |z.2 - y| ≤ δ → z.1 ∈ Icc s v → z.2 ∈ Icc s v → z.1 < z.2 →
        ∃ z ∈ N, z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧ hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2) := by
      intro z k1 k2 k3 k4 k5
      have k6 : z ∈ ball (y, y) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (by linarith) (by linarith)
      exact ⟨z, (hεN k6).1, k3, k4, k5, (hεN k6).2 k3 k4 k5⟩
    rcases le_total y ((s + v) / 2) with h3 | h3
    · exact key (y, y + δ) (by simp [hδ0.le]) (by simp [abs_of_pos hδ0]) hy
        ⟨by have := hy.1; simp only; linarith, by simp only; linarith⟩ (by simp only; linarith)
    · exact key (y - δ, y) (by simp [abs_of_pos hδ0]) (by simp [hδ0.le])
        ⟨by simp only; linarith, by have := hy.2; simp only; linarith⟩ hy (by simp only; linarith)
  have hsub : Icc s v ⊆ {y | Q y} := by
    have hcl : ∀ y ∈ Icc s v, y ∈ closure (Icc s v ∩ {y | Q y}) → Q y := by
      intro y hy hyc
      refine near y hy (Filter.frequently_iff.2 fun {N} hN => ?_)
      obtain ⟨W, hW, hWo, hyW⟩ := _root_.mem_nhds_iff.1 hN
      have h1 : (fun y : ℝ => (y, y)) ⁻¹' W ∈ 𝓝 y :=
        (hWo.preimage (continuous_id.prodMk continuous_id)).mem_nhds hyW
      obtain ⟨y', hy', hy1, hy2⟩ := mem_closure_iff_nhds.1 hyc _ h1
      obtain ⟨z, hz, hz'⟩ := hfr y' hy1 hy2 W (hWo.mem_nhds hy')
      exact ⟨z, hW hz, hz'⟩
    have hclosed : IsClosed (Icc s v ∩ {y | Q y}) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have hy1 : y ∈ Icc s v := closure_minimal inter_subset_left isClosed_Icc hy
      exact ⟨hy1, hcl y hy1 hy⟩
    intro y hy
    by_contra hyQ
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_Icc {y | Q y} (Icc s v ∩ {y | Q y})ᶜ hQo hclosed.isOpen_compl
      (fun z _ => (em (Q z)).imp id fun h h' => h h'.2) ⟨x, hx, near x hx h0⟩ ⟨y, hy, fun h' => hyQ h'.2⟩
    exact hz2 ⟨hz, hz1⟩
  exact ⟨h.cont, h.mono, h.pos, fun y hy => hsub hy⟩

/-- In almost every fibre the observation is the given one. -/
theorem ae_fiber_eq {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace S] {P : Measure Ω} {Λ : Measure S} [SFinite Λ] {F : Ω → X} (hF : AEMeasurable F P)
    {R : S → X} (hR : Measurable R) (hac : P.map F ≪ Λ.map R) {κ : Kernel X S} [IsMarkovKernel κ]
    (hκ : (Λ.map fun s => (R s, s)) = (Λ.map R) ⊗ₘ κ) : ∀ᵐ x ∂P, ∀ᵐ s ∂κ (F x), R s = F x := by
  have hm : Measurable fun s => (R s, s) := hR.prodMk measurable_id
  have hE : MeasurableSet {y : X × S | R y.2 = y.1} :=
    measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ y ∂(Λ.map R) ⊗ₘ κ, R y.2 = y.1 := by
    rw [← hκ]
    exact (ae_map_iff hm.aemeasurable hE).2 (ae_of_all _ fun _ => rfl)
  exact ae_of_ae_map hF (hac.ae_le (Measure.ae_ae_of_ae_compProd h1))

/-- **Short ordinary helpers of a ray of an arbitrary seed, as paths.** The statement `ConicHelp`, without the
heights. -/
def ConicPath (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (l : Sheet) (q : ℂ) (ρ : ℝ) (Λ : Measure (Std (ballWin q ρ))) (z : ℕ → ℂ) (φ : ℕ → ℝ)
    (κ : Kernel (Fld (ballWin q (ρ / 2))) (Std (ballWin q ρ))), IsProbabilityMeasure P → 0 < ρ →
    OnSheet P k b p θ h γ (ballWin q ρ) l →
    OrdinaryFamily (.proper (ballWin q ρ) 0) k Λ z φ Prod.fst raysOf → IsMarkovKernel κ →
    (Λ.map fun e => (restrictField (ballWin q (ρ / 2)) e.1, e)) =
      (Λ.map fun e => restrictField (ballWin q (ρ / 2)) e.1) ⊗ₘ κ →
    ∀ (π : ℕ → ℕ) (φ₀ : ℝ) (m : ℤ), Function.Injective π → (∀ i, φ (π i) = φ₀) →
      denseList (ballWin q ρ) (z ∘ π) → -θ * p.σ - m * p.r = -φ₀ * chi k →
    ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field (ballWin q (ρ / 2)) p (h x)), ∀ α β,
      let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ ball q (ρ / 2) → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        HelpP a (fun i => psg (ballWin q ρ) z φ k (raysOf e) (π i)) α β

/-- **Helpers from their paths and the readings of the heights.** -/
theorem conicHelp_of {k : ℝ} (hR : HeightRead k) (hC : ConicPath k) : ConicHelp k := by
  intro Ω _ P b p θ h γ l q ρ Λ z φ κ hP hρ hS hΛ hκ k1 π φ₀ m hπ hφ hd ho
  have hk := hΛ.1
  obtain ⟨Rd, R1, R2⟩ := hR
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ
  have hOV : insideCompactly (ballWin q (ρ / 2)) (ballWin q ρ) := inside_disc (by linarith)
  have hOV' : (ballWin q (ρ / 2)) ≤ (ballWin q ρ) := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points (ballWin q (ρ / 2))).Nonempty := (disc_facts (q := q) (half_pos hρ)).1.1
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hS
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have hlawF : Λ.map Prod.fst = gffLaw (ballWin q ρ) 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
  have hRm : Measurable fun e : Std (ballWin q ρ) => restrictField (ballWin q (ρ / 2)) e.1 :=
    (N25_2.measurable_restrictField hOV').comp measurable_fst
  have eR : Λ.map (fun e : Std (ballWin q ρ) => restrictField (ballWin q (ρ / 2)) e.1) = (gffLaw (ballWin q ρ) 0).map (restrictField (ballWin q (ρ / 2))) := by
    rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
  have hFA : AEMeasurable (fun x => l.field (ballWin q (ρ / 2)) p (h x)) P :=
    ((N25_2.measurable_add_fld _).comp
      (N25_2.measurable_restrictField (hOV'.trans a6))).comp_aemeasurable a4.1
  have acA : P.map (fun x => l.field (ballWin q (ρ / 2)) p (h x)) ≪ Λ.map fun e : Std (ballWin q ρ) => restrictField (ballWin q (ρ / 2)) e.1 := by
    rw [eR]; exact field_ac a1 a3 a4 g1 a6 hOne hOV.1 hOV.2 a7
  have hread := ae_fiber_eq hFA hRm acA k1
  -- the heights of the receiver
  have hA : ∀ᵐ x ∂P, ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → ball (ratC c) r ⊆ ball q (ρ / 2) → ∀ α β : ℝ,
      let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ ball (ratC c) r → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        Rd (ballWin (ratC c) r) (l.field (ballWin (ratC c) r) p (h x)) a α β := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun r => ?_
    by_cases hc : 0 < (r : ℝ) ∧ ball (ratC c) r ⊆ ball q (ρ / 2)
    swap
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hc
    have hle : ballWin (ratC c) r ≤ (ballWin q (ρ / 2)) := by
      show points (ballWin (ratC c) r) ⊆ points (ballWin q (ρ / 2)); rw [points_ball, points_ball]; exact hc.2
    have h1 := R1 P b p θ h γ (ballWin (ratC c) r) l hP
      ⟨a1, a2, a3, a4, a5, (hle.trans hOV').trans a6, over_mono (hle.trans hOV') a7⟩
    filter_upwards [h1] with x hx _ _ α β a h2 h3 h4 h5
    exact hx m α β h2 h3 (by rw [points_ball]; exact h4) h5
  -- the heights of the helpers
  have hB : ∀ᵐ e ∂Λ, ∀ (i : ℕ) (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → ball (ratC c) r ⊆ ball q (ρ / 2) →
      z i ∉ ball (ratC c) r → ∀ (N : ℤ) (α β : ℝ),
      let a := Passage.fromRay (ballWin q ρ) (z i) (raysOf e i) (.flow k 0 0) (φ i) 0
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ ball (ratC c) r →
        (∀ s ∈ Icc α β, (discSheet (z i) (ratC c) N).marked (ballWin q ρ) (raysOf e i) s 0) →
          Rd (ballWin (ratC c) r) (restrictField (ballWin (ratC c) r) e.1) a α β := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c => ae_all_iff.2 fun r => ?_
    by_cases hc : 0 < (r : ℝ) ∧ ball (ratC c) r ⊆ ball q (ρ / 2) ∧ z i ∉ ball (ratC c) r
    swap
    · exact ae_of_all _ fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    have hle : ballWin (ratC c) r ≤ (ballWin q (ρ / 2)) := by
      show points (ballWin (ratC c) r) ⊆ points (ballWin q (ρ / 2)); rw [points_ball, points_ball]; exact hc.2.1
    have h0 : ∀ᵐ e ∂Λ, ∀ (N : ℤ) (α β : ℝ), let a := Passage.fromRay (ballWin q ρ) (z i) (raysOf e i) (.flow k 0 0) (φ i) 0
        α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ ball (ratC c) r →
        (∀ s ∈ Icc α β, (discSheet (z i) (ratC c) N).marked (ballWin q ρ) (raysOf e i) s 0) →
          Rd (ballWin (ratC c) r) (restrictField (ballWin (ratC c) r) e.1) a α β := by
      refine ae_all_iff.2 fun N => ?_
      have h1 := R1 Λ (.proper (ballWin q ρ) 0) (.flow k 0 0) (φ i) Prod.fst (fun e => raysOf e i) (ballWin (ratC c) r)
        (discSheet (z i) (ratC c) N) hPΛ ⟨N26_1Fin.flow_good k hk, rfl, hΛ.2.1, hΛ.2.2.2.1, hΛ.2.2.2.2.1 i,
          hle.trans hOV', discSheet_over hc.1 hc.2.2 N⟩
      filter_upwards [h1] with e he α β a h2 h3 h4 h5
      have h6 := he 0 α β h2 h3 (by rw [points_ball]; exact h4) h5
      exact Eq.mp (congrArg (fun f => Rd (ballWin (ratC c) r) f (Passage.fromRay (ballWin q ρ) (z i) (raysOf e i)
        (.flow k 0 0) (φ i) 0) α β) (flow_field hk.1 _ _ _)) h6
    exact h0.mono fun e he _ _ _ => he
  have hBf := ae_fiber hFA hRm acA k1 (hB.and (ae_fine_all hΛ))
  have hpath := hC P b p θ h γ l q ρ Λ z φ κ hP hρ hS hΛ hκ k1 π φ₀ m hπ hφ hd ho
  filter_upwards [hread, hBf, hpath, hA, fa] with x x1 x2 x3 x4 x5
  filter_upwards [x1, x2, x3] with e y1 y2 y3
  intro α β a hαβ hI hsub hmk
  have pa : IsPath a := x5.isPath
  intro r u v hr hv hru huv hf O hO
  obtain ⟨i, s, hs, σ, h1, h2, h3, h4⟩ := y3 α β hαβ hI hsub hmk r u v hr hv hru huv hf O hO
  have hsv : s < v := hs.2.trans huv
  set cc := psg (ballWin q ρ) z φ k (raysOf e) (π i) with hcc
  have pc : IsPath cc := (y2.2 (π i)).isPath
  have hoff : cc.offset = a.offset := by
    show -φ (π i) * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = -θ * p.σ - m * p.r
    have e1 : (Seed.flow k 0 0).σ = chi k := rfl
    rw [ho, hφ i, e1]; simp
  refine ⟨i, s, hs, σ, ?_, hoff, h2, h3, h4⟩
  have hmaps : ∀ t ∈ Icc s v, σ t ∈ Icc (σ s) (σ v) := fun t ht =>
    ⟨h1.mono.monotoneOn ⟨le_rfl, hsv.le⟩ ht ht.1, h1.mono.monotoneOn ht ⟨hsv.le, le_rfl⟩ ht.2⟩
  have hsI : ∀ t ∈ Icc s v, t ∈ Icc r v := fun t ht => ⟨hs.1.le.trans ht.1, ht.2⟩
  refine h1.track hsv (fun t ht => pa.arc t (hf.2.1 (hsI t ht))) (fun t ht => pc.arc _ (h3.2.1 (hmaps t ht)))
    (x := (s + v) / 2) ⟨by linarith, by linarith⟩ ?_
  set t₁ := (s + v) / 2 with ht₁
  have ht₁' : t₁ ∈ Icc s v := ⟨by linarith, by linarith⟩
  have hpos₁ : cc.pos (σ t₁) = a.pos t₁ := h1.pos t₁ ht₁'
  have hfa : a.fresh t₁ := hf.2.2 t₁ (hsI _ ht₁')
  have hfc : cc.fresh (σ t₁) := h3.2.2 _ (hmaps _ ht₁')
  have hne : a.pos t₁ ≠ z (π i) := by
    have hal : σ t₁ ∈ N25_6Fin.Alive (around (ballWin q ρ) (z (π i))) (raysOf e (π i)) := fresh_mem hfc
    rw [← hpos₁]
    intro h0
    have h5 := (y2.2 (π i)).pos_eq (p := .flow k 0 0) (θ := φ (π i)) (j := 0) hal
    refine (y2.2 (π i)).ne_zero hal ?_
    have h6 : N25_6Fin.posAt (around (ballWin q ρ) (z (π i))) (raysOf e (π i)) (σ t₁) + z (π i) = z (π i) :=
      h5.symm.trans h0
    simpa using h6
  have ht₁a : t₁ ∈ Ioo α β := ⟨by linarith [hs.1], by linarith⟩
  obtain ⟨c, r₀, k2, k3, k4, k5⟩ := exists_ratball isOpen_ball (hsub ⟨t₁, Ioo_subset_Icc_self ht₁a, rfl⟩) hne
  obtain ⟨α₁, β₁, n1, n2, n3, n4⟩ := exists_stay hfa isOpen_ball k5
  obtain ⟨α', β', n1', n2', n3', n4'⟩ := exists_stay hfc isOpen_ball (hpos₁ ▸ k5)
  have hOc : ∀ t ∈ Icc α' β', cc.pos t ∈ points (ballWin (ratC c) r₀) := fun t ht => by
    rw [points_ball]; exact n4' ⟨t, ht, rfl⟩
  obtain ⟨N, hN⟩ := exists_marked k2 k4 (y2.2 (π i)) (fresh_mem hfc) (by
    rw [(y2.2 (π i)).atPoint_eq (p := .flow k 0 0) (θ := φ (π i)) (j := 0) (fresh_mem hfc)]
    exact hOc _ ⟨n1'.le, n2'.le⟩) 0
  have hmc : ∀ t ∈ Icc α' β', (discSheet (z (π i)) (ratC c) N).marked (ballWin q ρ) (raysOf e (π i)) t 0 :=
    fun t ht => Fine.marked_persist (p := .flow k 0 0) (θ := φ (π i)) (y2.2 (π i)) (discSheet_over k2 k4 N)
      isPreconnected_Icc n3' hOc ⟨n1'.le, n2'.le⟩ ht hN
  have b1 := y2.1 (π i) c r₀ k2 k3 k4 N α' β' (n1'.trans n2') n3' n4' hmc
  have m1 : max α₁ α < t₁ := max_lt n1 ht₁a.1
  have m2 : t₁ < min β₁ β := lt_min n2 ht₁a.2
  have m3 : Icc (max α₁ α) (min β₁ β) ⊆ Icc α₁ β₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have m4 : Icc (max α₁ α) (min β₁ β) ⊆ Icc α β := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have b2 := x4 c r₀ k2 k3 (max α₁ α) (min β₁ β) (m1.trans m2) (m3.trans n3)
    ((image_mono m3).trans n4) fun t ht => hmk t (m4 ht)
  have b3 : restrictField (ballWin (ratC c) r₀) e.1 = l.field (ballWin (ratC c) r₀) p (h x) := by
    have hle : ballWin (ratC c) r₀ ≤ ballWin q (ρ / 2) := by
      show points (ballWin (ratC c) r₀) ⊆ points (ballWin q (ρ / 2)); rw [points_ball, points_ball]; exact k3
    have b4 := congrArg (restrictField (ballWin (ratC c) r₀)) y1
    rw [restrict_field hle (hOV'.trans a6) (over_mono hOV' a7)] at b4
    exact (restrict_restrict hle hOV' _).symm.trans b4
  rw [b3] at b1
  -- a time after `t₁`
  have hcσ : ContinuousWithinAt σ (Icc s v) t₁ := h1.cont t₁ ht₁'
  have b5 : ∀ᶠ t in 𝓝[>] t₁, t < v ∧ t < min β₁ β ∧ σ t < β' := by
    have b6 : ∀ᶠ t in 𝓝[>] t₁, t < v ∧ t < min β₁ β :=
      nhdsWithin_le_nhds ((eventually_lt_nhds (show t₁ < v by linarith)).and (eventually_lt_nhds m2))
    have b7 : ∀ᶠ t in 𝓝[Icc s v] t₁, σ t < β' := hcσ.eventually (eventually_lt_nhds n2')
    have b8 : 𝓝[>] t₁ ≤ 𝓝[Icc s v] t₁ := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (show t₁ < v by linarith)]
      exact nhdsWithin_mono _ fun t ht => ⟨ht₁'.1.trans ht.1.le, ht.2.le⟩
    filter_upwards [b6, b8 b7] with t c1 c2 using ⟨c1.1, c1.2, c2⟩
  obtain ⟨v₁, ⟨d1, d2, d3⟩, d4⟩ := (b5.and self_mem_nhdsWithin).exists
  have d4' : t₁ < v₁ := d4
  have d5 : ∀ t ∈ Icc t₁ v₁, t ∈ Icc s v := fun t ht => ⟨ht₁'.1.trans ht.1, ht.2.trans d1.le⟩
  have b9 := R2 _ _ a cc _ _ _ _ t₁ v₁ σ pa pc b2 b1 m1 d4' d2 n1' d3 (h1.sub ht₁'.1 d1.le)
    (fun t ht => hf.2.2 t (hsI _ (d5 t ht))) fun t ht => h3.2.2 _ (hmaps _ (d5 t ht))
  exact b9.mono fun w hw => ⟨d5 _ hw.1, d5 _ hw.2.1, hw.2.2.1, hw.2.2.2⟩

end IGBlueprint.Lib.N27_5Fin
