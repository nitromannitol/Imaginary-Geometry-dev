import IGBlueprint.Lib.N27_5CnlRead

/-!
# Node 28.2: the heights of a helper, and the second helper

`Rds`: the readings of the heights of the two rays in the rational discs of a window. `track_of_foll`: with these
readings a helper which follows the path of the receiver follows it with the same heights. `second`: a second
helper, which joins the first one just before the first one joins the receiver, has its whole closed past off the
arc of the receiver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin

/-- One relation between fields, passages and time intervals. -/
abbrev HRel := (O : Window) → Fld O → Passage → ℝ → ℝ → Prop

/-- The second clause of `HeightRead`. -/
def Reads2 (k : ℝ) (Rd : HRel) : Prop :=
  ∀ (O : Window) (h : Fld O) (a b : Passage) (α β α' β' s v : ℝ) (σ : ℝ → ℝ), IsPath a → IsPath b →
    Rd O h a α β → Rd O h b α' β' → α < s → s < v → v < β → α' < σ s → σ v < β' → Foll a b s v σ →
    (∀ t ∈ Icc s v, a.fresh t) → (∀ t ∈ Icc s v, b.fresh (σ t)) →
      ∃ᶠ z in 𝓝 (s, s), z.1 ∈ Icc s v ∧ z.2 ∈ Icc s v ∧ z.1 < z.2 ∧
        hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)

/-- The heights of the receiver in the rational discs of `O`, for the field `H` of the sheet. -/
def RdsA (Rd : HRel) (O : Window) (H : (B : Window) → Fld B) (mk : ℝ → Prop) (a : Passage) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → ball (ratC c) r ⊆ points O → ∀ α β : ℝ, α < β → Icc α β ⊆ a.I →
    a.pos '' Icc α β ⊆ ball (ratC c) r → (∀ s ∈ Icc α β, mk s) → Rd (ballWin (ratC c) r) (H _) a α β

/-- The heights of a ray from `z` in the rational discs of `O` which do not contain `z`. -/
def RdsB (Rd : HRel) (O V : Window) (H : (B : Window) → Fld B) (z : ℂ) (γ : Ray) (b : Passage) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → ball (ratC c) r ⊆ points O → z ∉ ball (ratC c) r → ∀ (N : ℤ) (α β : ℝ),
    α < β → Icc α β ⊆ b.I → b.pos '' Icc α β ⊆ ball (ratC c) r →
      (∀ s ∈ Icc α β, (discSheet z (ratC c) N).marked V γ s 0) → Rd (ballWin (ratC c) r) (H _) b α β

/-- **Equal readings give equal heights along the arc.** -/
theorem track_of_foll {k φ : ℝ} {Rd : HRel} (R2 : Reads2 k Rd) {O V : Window} {H : (B : Window) → Fld B}
    {mk : ℝ → Prop} {a : Passage} (pa : IsPath a) (hA : RdsA Rd O H mk a) {z : ℂ} {γ : Ray}
    (hγ : Fine (around V z) γ) (hB : RdsB Rd O V H z γ (Passage.ray V z γ k φ)) {s v α β : ℝ} {σ : ℝ → ℝ}
    (hα : α < s) (hsv : s < v) (hβ : v < β) (hI : Icc α β ⊆ a.I) (hO : a.pos '' Icc α β ⊆ points O)
    (hmk : ∀ t ∈ Icc α β, mk t) (h1 : Foll a (Passage.ray V z γ k φ) s v σ) (hfa : ∀ t ∈ Icc s v, a.fresh t)
    (h3 : (Passage.ray V z γ k φ).freshInterval (σ s) (σ v)) : Track a (Passage.ray V z γ k φ) k s v σ := by
  set cc := Passage.ray V z γ k φ with hcc
  have pc : IsPath cc := hγ.isPath
  have hmaps : ∀ t ∈ Icc s v, σ t ∈ Icc (σ s) (σ v) := fun t ht =>
    ⟨h1.mono.monotoneOn ⟨le_rfl, hsv.le⟩ ht ht.1, h1.mono.monotoneOn ht ⟨hsv.le, le_rfl⟩ ht.2⟩
  have hsI : ∀ t ∈ Icc s v, t ∈ Icc α β := fun t ht => ⟨hα.le.trans ht.1, ht.2.trans hβ.le⟩
  refine h1.track hsv (fun t ht => pa.arc t (hI (hsI t ht))) (fun t ht => pc.arc _ (h3.2.1 (hmaps t ht)))
    (x := (s + v) / 2) ⟨by linarith, by linarith⟩ ?_
  set t₁ := (s + v) / 2 with ht₁
  have ht₁' : t₁ ∈ Icc s v := ⟨by linarith, by linarith⟩
  have hpos₁ : cc.pos (σ t₁) = a.pos t₁ := h1.pos t₁ ht₁'
  have hfc : cc.fresh (σ t₁) := h3.2.2 _ (hmaps _ ht₁')
  have hal : σ t₁ ∈ N25_6Fin.Alive (around V z) γ := fresh_mem hfc
  have hne : a.pos t₁ ≠ z := by
    rw [← hpos₁]
    intro h0
    have h5 := hγ.pos_eq (p := .flow k 0 0) (θ := φ) (j := 0) hal
    refine hγ.ne_zero hal ?_
    have h6 : N25_6Fin.posAt (around V z) γ (σ t₁) + z = z := h5.symm.trans h0
    simpa using h6
  have ht₁a : t₁ ∈ Ioo α β := ⟨by linarith, by linarith⟩
  obtain ⟨c, r₀, k2, k3, k4, k5⟩ := exists_ratball O.isOpen (hO ⟨t₁, Ioo_subset_Icc_self ht₁a, rfl⟩) hne
  obtain ⟨α₁, β₁, n1, n2, n3, n4⟩ := exists_stay (hfa _ ht₁') isOpen_ball k5
  obtain ⟨α', β', n1', n2', n3', n4'⟩ := exists_stay hfc isOpen_ball (hpos₁ ▸ k5)
  have hOc : ∀ t ∈ Icc α' β', cc.pos t ∈ points (ballWin (ratC c) r₀) := fun t ht => by
    rw [points_ball]; exact n4' ⟨t, ht, rfl⟩
  obtain ⟨N, hN⟩ := exists_marked k2 k4 hγ hal (by
    rw [hγ.atPoint_eq (p := .flow k 0 0) (θ := φ) (j := 0) hal]
    exact hOc _ ⟨n1'.le, n2'.le⟩) 0
  have hmc : ∀ t ∈ Icc α' β', (discSheet z (ratC c) N).marked V γ t 0 := fun t ht =>
    Fine.marked_persist (l := discSheet z (ratC c) N) (p := .flow k 0 0) (θ := φ) hγ (discSheet_over k2 k4 N)
      isPreconnected_Icc n3' hOc ⟨n1'.le, n2'.le⟩ ht hN
  have b1 := hB c r₀ k2 k3 k4 N α' β' (n1'.trans n2') n3' n4' hmc
  have m1 : max α₁ α < t₁ := max_lt n1 ht₁a.1
  have m2 : t₁ < min β₁ β := lt_min n2 ht₁a.2
  have m3 : Icc (max α₁ α) (min β₁ β) ⊆ Icc α₁ β₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have m4 : Icc (max α₁ α) (min β₁ β) ⊆ Icc α β := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have b2 := hA c r₀ k2 k3 (max α₁ α) (min β₁ β) (m1.trans m2) (m3.trans n3)
    ((image_mono m3).trans n4) fun t ht => hmk t (m4 ht)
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
    (fun t ht => hfa t (d5 t ht)) fun t ht => h3.2.2 _ (hmaps _ (d5 t ht))
  exact b9.mono fun w hw => ⟨d5 _ hw.1, d5 _ hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- The closed past splits at a time. -/
theorem earlier_split {c : Passage} (pc : IsPath c) {w t : ℝ} (hw : w ∈ c.I) (ht : t ∈ c.I) :
    c.earlier t ⊆ c.earlier w ∪ c.pos '' Icc w t := by
  have h1 : IsClosed (c.earlier w ∪ c.pos '' Icc w t) :=
    isClosed_earlier.union (isCompact_Icc.image_of_continuousOn (pc.contIcc hw ht)).isClosed
  refine closure_minimal ?_ h1
  rintro _ ⟨x, ⟨hxI, hx⟩, rfl⟩
  rcases le_total x w with h2 | h2
  · exact Or.inl (subset_closure ⟨x, ⟨hxI, h2⟩, rfl⟩)
  · exact Or.inr ⟨x, ⟨h2, hx⟩, rfl⟩

/-- **The second helper.** The passage `b` joins `a` at `s` inside the open set `U` and follows it with the same
heights for a while. A helper of `b` which joins `b` just before has its whole closed past in `U`, and meets the arc
of `a` only at `s`. -/
theorem second {a b : Passage} {f : ℕ → Passage} {k r₀ r u v s α β : ℝ} {σ : ℝ → ℝ} {K U : Set ℂ} (pa : IsPath a)
    (pb : IsPath b) (pf : ∀ j, IsPath (f j)) (hJ : Joins a b K r₀ r u v s σ) (hsv : s < v) (hKU : K ⊆ U)
    (hU : IsOpen U) (hr₀ : r₀ < r) (hI : Icc r₀ v ⊆ a.I)
    (hT : ∀ v' ∈ Ioo s v, b.freshInterval (σ s) (σ v') → Track a b k s v' σ)
    (hH : ∀ α β : ℝ, Help b f k α β) :
    ∃ j, ∃ t ∈ (f j).I, (f j).fresh t ∧ (f j).earlier t ⊆ U ∧ (f j).earlier t ∩ a.pos '' Icc r₀ v ⊆ {a.pos s} ∧
      a.matchedOut (f j) k s t := by
  obtain ⟨p₁, q₁, h1, h2, h3, h4, h5⟩ := exists_freshInterval pb hJ.fresh (show σ s - 1 < σ s by linarith)
    (hJ.foll.mono ⟨le_rfl, hsv.le⟩ ⟨hsv.le, le_rfl⟩ hsv)
  obtain ⟨v', hv', hq⟩ := intermediate_value_Icc hsv.le hJ.foll.cont ⟨h3.le, h4.le⟩
  have hsv' : s < v' := lt_of_le_of_ne hv'.1 fun h => by rw [h, hq] at h3; exact lt_irrefl _ h3
  have hv'v : v' < v := lt_of_le_of_ne hv'.2 fun h => by rw [← hq, h] at h4; exact lt_irrefl _ h4
  have T1 : Track a b k s v' σ := hT v' ⟨hsv', hv'v⟩ (hq ▸ fresh_sub h5 h2.le h3 le_rfl)
  have hsb : σ s ∈ b.I := fresh_mem hJ.fresh
  have hpb : p₁ ∈ b.I := h5.2.1 ⟨le_rfl, h5.1.le⟩
  -- the neighbourhood of the start of the second helper
  have hcl : IsClosed (a.pos '' Icc r₀ v) := (isCompact_Icc.image_of_continuousOn (pa.cont.mono hI)).isClosed
  have hO : U ∩ (a.pos '' Icc r₀ v)ᶜ ∈ 𝓝 (b.pos p₁) := (hU.inter hcl.isOpen_compl).mem_nhds
    ⟨hKU (hJ.near (subset_closure ⟨p₁, ⟨hpb, h2.le⟩, rfl⟩)), by
      rintro ⟨y, hy, he⟩; exact hJ.off p₁ h2 y hy he.symm⟩
  obtain ⟨j, s₁, hs₁, τ, T2, -, h6, h7, -⟩ := hH (p₁ - 1) (q₁ + 1) p₁ (σ s) q₁ (by linarith) (by linarith) h2 h3 h5 _ hO
  have hsm : σ s ∈ Icc s₁ q₁ := ⟨hs₁.2.le, h3.le⟩
  have hs1m : s₁ ∈ Icc s₁ q₁ := ⟨le_rfl, hs₁.2.le.trans h3.le⟩
  have hlt : τ (σ s) < τ q₁ := T2.mono hsm ⟨hs1m.2, le_rfl⟩ h3
  have hle : τ s₁ < τ (σ s) := T2.mono hs1m hsm hs₁.2
  have hfr : (f j).freshInterval (τ (σ s)) (τ q₁) := fresh_sub h7 hle.le hlt le_rfl
  have htI : τ (σ s) ∈ (f j).I := hfr.2.1 ⟨le_rfl, hlt.le⟩
  have hwI : τ s₁ ∈ (f j).I := h7.2.1 ⟨le_rfl, h7.1.le⟩
  have hsplit := earlier_split (pf j) hwI htI
  -- the arc of the second helper before it reaches `a`
  have harc : ∀ w ∈ (f j).pos '' Icc (τ s₁) (τ (σ s)), ∃ x ∈ Icc s₁ (σ s), b.pos x = w := by
    rintro _ ⟨y, hy, rfl⟩
    have T3 := T2.mono' (s' := s₁) (u' := σ s) le_rfl h3.le
    rw [← T3.image hs₁.2.le] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, (T3.pos x hx).symm⟩
  have hxI : ∀ x ∈ Icc s₁ (σ s), x ∈ b.I := fun x hx => h5.2.1 ⟨hs₁.1.le.trans hx.1, hx.2.trans h3.le⟩
  refine ⟨j, τ (σ s), htI, hfr.2.2 _ ⟨le_rfl, hlt.le⟩, fun w hw => ?_, ?_, ?_⟩
  · rcases hsplit hw with h8 | h8
    · exact (h6 h8).1
    · obtain ⟨x, hx, rfl⟩ := harc w h8
      exact hKU (hJ.near (subset_closure ⟨x, ⟨hxI x hx, hx.2⟩, rfl⟩))
  · rintro w ⟨hw, hwa⟩
    rcases hsplit hw with h8 | h8
    · exact absurd hwa (h6 h8).2
    · obtain ⟨x, hx, rfl⟩ := harc w h8
      obtain ⟨y, hy, he⟩ := hwa
      rcases hx.2.lt_or_eq with h9 | rfl
      · exact absurd he.symm (hJ.off x h9 y hy)
      · exact hJ.foll.pos s ⟨le_rfl, hsv.le⟩
  · have T4 : Track a (f j) k s v' (τ ∘ σ) := T1.trans (hq ▸ T2.mono' (s' := σ s) (u' := q₁) hs₁.2.le le_rfl)
    have hI' : Icc s v' ⊆ a.I := fun x hx => hI ⟨hr₀.le.trans (hJ.lo.le.trans hx.1), hx.2.trans hv'v.le⟩
    have h10 : (f j).freshInterval ((τ ∘ σ) s) ((τ ∘ σ) v') := by
      show (f j).freshInterval (τ (σ s)) (τ (σ v')); rw [hq]; exact hfr
    exact ⟨v', hI' ⟨hsv'.le, le_rfl⟩, (τ ∘ σ) v', h10.2.1 ⟨h10.1.le, le_rfl⟩, hsv', h10.1,
      agreesOn_of_track pa (pf j) hsv' hI' T4 h10⟩

end IGBlueprint.Lib.N27_5Cnl
