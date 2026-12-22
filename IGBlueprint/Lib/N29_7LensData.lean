import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N27_1TurnShift

/-!
# Node 29.7: the cuts of the three lines by an incident lens

For strip data and a lens incident to the two walls, the entry and the exit of the lens are pins
of all three lines, and each line meets the closed room exactly between these two pins. The
strip data are invariant under a common deck translation, which is how the lines are grounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N29_7

open IGBlueprint Lib.N29_1 Lib.N29_5

variable {a b c : Passage}

/-- A line cuts the closed room of a lens in one parameter interval, from entry to exit. -/
structure LineCut (l : Lens) (g : Passage) (w₁ w₂ : ℝ) : Prop where
  m1 : w₁ ∈ Icc (0 : ℝ) 1
  m2 : w₂ ∈ Icc (0 : ℝ) 1
  lt : w₁ < w₂
  entry : l.entry = pt (phi g.pos w₁)
  exit : l.exit = pt (phi g.pos w₂)
  mem : ∀ w ∈ Icc (0 : ℝ) 1, pt (phi g.pos w) ∈ closure l.room ↔ w ∈ Icc w₁ w₂

/-- The room of an incident lens and its three lines. -/
structure CellData (l : Lens) (a b c : Passage) : Prop where
  cutA : ∃ v₁ v₂, LineCut l a v₁ v₂
  cutB : ∃ w₁ w₂, LineCut l b w₁ w₂
  cutC : ∃ u₁ u₂, LineCut l c u₁ u₂
  finite : ∀ q ∈ closure l.room, q ≠ pole
  inside : ∀ y : ℂ, pt y ∈ closure l.room → pt y ≠ l.entry → pt y ≠ l.exit → y ∈ diamond

theorem cell_data (hs : StripData a b c) {l : Lens} (hl : l.incident a c) :
    CellData l a b c := by
  have ho := pinOrder hs
  have hcross := cells_cross hs ho l hl
  obtain ⟨⟨hunif, hmaps, -, hbij, -⟩, hcomp, hpa, hpc, -, -⟩ := hl
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨u₁, u₂, v₁, v₂, e, hU⟩ := exc_of_isComp hs ho hcomp
  have hvlt := e.vlt hs ho
  obtain ⟨hopen, -, hbound, -, -⟩ := cell_props e hs ho
  set D := cell a c u₁ u₂ v₁ v₂ with hD
  set J := loop a c u₁ u₂ v₁ v₂ with hJ
  have hroom : l.room = pt '' D := by
    change packed '' points l.dom = _
    rw [hU]
    exact packed_image e
  have hcl : closure D = D ∪ J := cell_closure e hs ho
  have hclroom : closure l.room = pt '' (D ∪ J) := by
    rw [hroom, (frontier_pt hopen hbound).1, hcl]
  have himg : ∀ q ∈ l.room, ∃ z ∈ half, l.chart z = q := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    refine ⟨z, hz, ?_⟩
    obtain ⟨w', hw', h'⟩ := hmaps hz
    have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
    rw [← h', unpack_packed] at h2
    rw [← h', h2]
  have h0 : pt 0 ∈ closure half := by
    have h : (0 : ℂ) ∈ closure H := by
      refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · show 0 < (((ε / 2 : ℝ) : ℂ) * I).im
        simp [hε]
      · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)
  have hinf : pole ∈ closure half := by
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * I‖) = fun n : ℕ => (n : ℝ) + 1 := by
        funext n
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * I)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rwa [coclosedCompact_eq_cocompact]
    refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
    show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * I).im
    simp
    positivity
  have h0n : pt 0 ∉ half := by
    rintro ⟨z, hz, h⟩
    have h1 : z = 0 := OnePoint.coe_injective h
    have h2 : 0 < z.im := hz
    rw [h1] at h2
    simp at h2
  have hinfn : pole ∉ half := OnePoint.infty_notMem_image_coe
  have hbdy : ∀ p ∈ closure half, p ∉ half → l.chart p ∈ pt '' J := by
    intro p hp hpn
    have h1 := hbij.mapsTo hp
    have h2 : l.chart p ∉ l.room := by
      intro h
      obtain ⟨z, hz, e'⟩ := himg _ h
      exact hpn (hbij.injOn (subset_closure hz) hp e' ▸ hz)
    rw [hclroom] at h1
    obtain ⟨w, hw | hw, e'⟩ := h1
    · exact absurd (hroom ▸ e' ▸ mem_image_of_mem pt hw) h2
    · exact ⟨w, hw, e'⟩
  set x : Sph := pt (phi a.pos v₁) with hx
  set y : Sph := pt (phi a.pos v₂) with hy
  have hxy : x ≠ y := fun h =>
    hvlt.ne (injOn_phi ha e.v1 e.v2 (OnePoint.coe_injective h))
  have pinned : ∀ q ∈ pt '' J, q ∈ a.packedLine.trace → q ∈ c.packedLine.trace →
      q = x ∨ q = y := by
    rintro q ⟨w, hw, rfl⟩ hqa hqc
    rw [trace_line a ha] at hqa
    rw [trace_line c hc] at hqc
    obtain ⟨_, ⟨s, hs', rfl⟩, es⟩ := hqa
    obtain ⟨_, ⟨r, hr, rfl⟩, er⟩ := hqc
    have es' := OnePoint.coe_injective es
    have er' := OnePoint.coe_injective er
    rcases hw with ⟨s0, hs0, rfl⟩ | ⟨r0, hr0, rfl⟩
    · have h1 : s = s0 := injOn_phi ha hs' ⟨e.v1.1.trans hs0.1, hs0.2.trans e.v2.2⟩ es'
      rcases hs0.1.eq_or_lt with h | h
      · exact Or.inl (by rw [← h])
      rcases hs0.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h'])
      exact absurd ⟨r, hr, er'⟩ (e.mid_a hs ho ⟨h, h'⟩)
    · have h1 : r = r0 := injOn_phi hc hr ⟨e.u1.1.trans hr0.1, hr0.2.trans e.u2.2⟩ er'
      rcases hr0.1.eq_or_lt with h | h
      · exact Or.inl (by rw [← h, ← e.e1])
      rcases hr0.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h', ← e.e2])
      exact absurd ⟨s, hs', es'⟩ (e.miss r0 ⟨h, h'⟩)
  have hent : l.entry = x ∨ l.entry = y :=
    pinned _ (hbdy _ h0 h0n) hpa.1 hpc.1
  have hext : l.exit = x ∨ l.exit = y :=
    pinned _ (hbdy _ hinf hinfn) hpa.2.1 hpc.2.1
  have hne : l.entry ≠ l.exit := fun h => by
    have := hbij.injOn h0 hinf h
    exact OnePoint.coe_ne_infty _ this
  have hends : l.entry = x ∧ l.exit = y := by
    rcases hent with h1 | h1 <;> rcases hext with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hpa
      exact absurd ((precedes_line a ha e.v2 e.v1).1 hpa) (not_le.2 hvlt)
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨hent', hext'⟩ := hends
  have mem_iff : ∀ q : ℂ, pt q ∈ closure l.room ↔ q ∈ D ∪ J := by
    intro q
    rw [hclroom, pt_inj.mem_set_image]
  have ex : phi a.pos v₁ = phi c.pos u₁ := e.e1
  have ey : phi a.pos v₂ = phi c.pos u₂ := e.e2
  refine ⟨⟨v₁, v₂, e.v1, e.v2, hvlt, hent', hext', fun w hw => ?_⟩, ?_,
    ⟨u₁, u₂, e.u1, e.u2, e.lt, hent'.trans (congrArg pt ex), hext'.trans (congrArg pt ey),
      fun w hw => ?_⟩, ?_, ?_⟩
  · rw [mem_iff]
    constructor
    · rintro (h | ⟨s, hs', h⟩ | ⟨r, hr, h⟩)
      · exact absurd h (disjoint_left.1 (cell_off_a e hs ho) (mem_image_of_mem _ hw))
      · have h1 : s = w :=
          injOn_phi ha ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩ hw h
        exact h1 ▸ hs'
      · have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩
        rcases hr.1.eq_or_lt with h1 | h1
        · have : w = v₁ := injOn_phi ha hw e.v1 (by rw [← h, ← h1, ex])
          rw [this]; exact ⟨le_rfl, hvlt.le⟩
        rcases hr.2.eq_or_lt with h2 | h2
        · have : w = v₂ := injOn_phi ha hw e.v2 (by rw [← h, h2, ey])
          rw [this]; exact ⟨hvlt.le, le_rfl⟩
        exact absurd ⟨w, hw, h.symm⟩ (e.miss r ⟨h1, h2⟩)
    · intro h
      exact Or.inr (Or.inl ⟨w, h, rfl⟩)
  · obtain ⟨hprec, htr, -⟩ := hcross
    have onb : ∀ q ∈ b.packedLine.trace, ∃ w ∈ Icc (0 : ℝ) 1, q = pt (phi b.pos w) := by
      intro q hq
      rw [trace_line b hb] at hq
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hq
      exact ⟨w, hw, rfl⟩
    obtain ⟨w₁, hw1, e1⟩ := onb _ hprec.1
    obtain ⟨w₂, hw2, e2⟩ := onb _ hprec.2.1
    have hwlt : w₁ < w₂ := by
      have h := hprec
      rw [e1, e2] at h
      refine lt_of_le_of_ne ((precedes_line b hb hw1 hw2).1 h) fun h' => hne ?_
      rw [e1, e2, h']
    refine ⟨w₁, w₂, hw1, hw2, hwlt, e1, e2, fun w hw => ?_⟩
    have hbw := (between_line b hb hw1 hw2 hwlt).1
    rw [← e1, ← e2] at hbw
    have hmem : pt (phi b.pos w) ∈ b.packedLine.trace := by
      rw [trace_line b hb]
      exact mem_image_of_mem _ (mem_image_of_mem _ hw)
    constructor
    · intro h
      have h' : pt (phi b.pos w) ∈ (b.packedLine.between l.entry l.exit).trace := by
        rw [htr]
        exact ⟨hmem, h⟩
      rw [hbw] at h'
      obtain ⟨_, ⟨s, hs', rfl⟩, h''⟩ := h'
      have : s = w := injOn_phi hb ⟨hw1.1.trans hs'.1, hs'.2.trans hw2.2⟩ hw
        (OnePoint.coe_injective h'')
      exact this ▸ hs'
    · intro h
      have h' : pt (phi b.pos w) ∈ (b.packedLine.between l.entry l.exit).trace := by
        rw [hbw]
        exact mem_image_of_mem _ (mem_image_of_mem _ h)
      rw [htr] at h'
      exact h'.2
  · rw [mem_iff]
    constructor
    · rintro (h | ⟨s, hs', h⟩ | ⟨r, hr, h⟩)
      · exact absurd h (disjoint_left.1 (cell_off_c e hs ho) (mem_image_of_mem _ hw))
      · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩
        rcases hs'.1.eq_or_lt with h1 | h1
        · have : w = u₁ := injOn_phi hc hw e.u1 (by rw [← h, ← h1, ex])
          rw [this]; exact ⟨le_rfl, e.lt.le⟩
        rcases hs'.2.eq_or_lt with h2 | h2
        · have : w = u₂ := injOn_phi hc hw e.u2 (by rw [← h, h2, ey])
          rw [this]; exact ⟨e.lt.le, le_rfl⟩
        exact absurd ⟨w, hw, h.symm⟩ (e.mid_a hs ho ⟨h1, h2⟩)
      · have h1 : r = w :=
          injOn_phi hc ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩ hw h
        exact h1 ▸ hr
    · intro h
      exact Or.inr (Or.inr ⟨w, h, rfl⟩)
  · intro q hq h
    rw [hclroom] at hq
    obtain ⟨_, -, h'⟩ := hq
    exact OnePoint.coe_ne_infty _ (h'.trans h)
  · intro q hq hqx hqy
    rw [mem_iff] at hq
    rcases hq with h | ⟨s, hs', h⟩ | ⟨r, hr, h⟩
    · exact cell_diamond e h
    · have h1 : v₁ < s := hs'.1.lt_of_ne fun h1 => hqx (by rw [hent', hx, ← h, h1])
      have h2 : s < v₂ := hs'.2.lt_of_ne fun h2 => hqy (by rw [hext', hy, ← h, h2])
      rw [← h]
      exact phi_diamond _ ⟨e.v1.1.trans_lt h1, h2.trans_le e.v2.2⟩
    · have h1 : u₁ < r := hr.1.lt_of_ne fun h1 =>
        hqx (by rw [hent', hx, ex, ← h, h1])
      have h2 : r < u₂ := hr.2.lt_of_ne fun h2 =>
        hqy (by rw [hext', hy, ey, ← h, h2])
      rw [← h]
      exact phi_diamond _ ⟨e.u1.1.trans_lt h1, h2.trans_le e.u2.2⟩

/-- A passage translated by whole turns in the logarithmic coordinate. -/
def deckBy (n : ℤ) (a : Passage) : Passage := ⟨a.I, deck n ∘ a.pos, a.arg, a.offset⟩

theorem line_deckBy (n : ℤ) (h : a.line) : (deckBy n a).line := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hre : Complex.re ∘ (deck n ∘ a.pos) = Complex.re ∘ a.pos := by
    funext t
    simp [deck]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · change Continuous fun t => a.pos t + fullTurn * n * I
    exact h2.add continuous_const
  · intro s t hst
    exact h3 (add_right_cancel (show a.pos s + fullTurn * n * I = a.pos t + fullTurn * n * I
      from hst))
  · change Tendsto (Complex.re ∘ (deck n ∘ a.pos)) atBot atBot
    rwa [hre]
  · change Tendsto (Complex.re ∘ (deck n ∘ a.pos)) atTop atTop
    rwa [hre]

theorem mem_component_translate (v : ℝ → ℂ) (τ x z : ℂ) :
    z ∈ connectedComponentIn (range fun t => v t + τ)ᶜ x ↔
      z - τ ∈ connectedComponentIn (range v)ᶜ (x - τ) := by
  set h : ℂ ≃ₜ ℂ := Homeomorph.addRight τ with hh
  have hr : (range fun t => v t + τ)ᶜ = h '' (range v)ᶜ := by
    rw [image_compl_eq h.bijective, ← range_comp]
    rfl
  have hx : h (x - τ) = x := sub_add_cancel x τ
  by_cases hm : x - τ ∈ (range v)ᶜ
  · have e := h.image_connectedComponentIn hm
    rw [hx, ← hr] at e
    rw [← e]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [show h w - τ = w from add_sub_cancel_right w τ]
    · exact fun hz => ⟨z - τ, hz, sub_add_cancel z τ⟩
  · have hm' : x ∉ (range fun t => v t + τ)ᶜ := by
      rw [hr, ← hx, h.injective.mem_set_image]
      exact hm
    rw [connectedComponentIn_eq_empty hm, connectedComponentIn_eq_empty hm']
    simp

theorem mem_above_deckBy (n : ℤ) (z : ℂ) :
    z ∈ (deckBy n a).above ↔ z - fullTurn * n * I ∈ a.above := by
  have e : ∀ y : ℝ, (y : ℂ) * I - fullTurn * n * I = ((y - fullTurn * n : ℝ) : ℂ) * I := by
    intro y
    push_cast
    ring
  change (∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn
      (range fun t => a.pos t + fullTurn * n * I)ᶜ (y * I)) ↔
    ∀ᶠ y : ℝ in atTop, z - fullTurn * n * I ∈ connectedComponentIn (range a.pos)ᶜ (y * I)
  conv_rhs => rw [← (OrderIso.subRight (fullTurn * n)).map_atTop, eventually_map]
  refine eventually_congr (Eventually.of_forall fun y => ?_)
  rw [mem_component_translate, e]
  rfl

theorem mem_below_deckBy (n : ℤ) (z : ℂ) :
    z ∈ (deckBy n a).below ↔ z - fullTurn * n * I ∈ a.below := by
  have e : ∀ y : ℝ, (y : ℂ) * I - fullTurn * n * I = ((y - fullTurn * n : ℝ) : ℂ) * I := by
    intro y
    push_cast
    ring
  change (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn
      (range fun t => a.pos t + fullTurn * n * I)ᶜ (y * I)) ↔
    ∀ᶠ y : ℝ in atBot, z - fullTurn * n * I ∈ connectedComponentIn (range a.pos)ᶜ (y * I)
  conv_rhs => rw [← (OrderIso.subRight (fullTurn * n)).map_atBot, eventually_map]
  refine eventually_congr (Eventually.of_forall fun y => ?_)
  rw [mem_component_translate, e]
  rfl

theorem stripData_deckBy (n : ℤ) (hs : StripData a b c) :
    StripData (deckBy n a) (deckBy n b) (deckBy n c) := by
  obtain ⟨ha, hb, hc, hca, hbet, hsh⟩ := hs
  refine ⟨line_deckBy n ha, line_deckBy n hb, line_deckBy n hc, ?_, ?_, ?_⟩
  · funext t
    have h := congrFun hca t
    simp only [deckBy, Function.comp_apply] at h ⊢
    rw [h]
    simp only [deck]
    ring
  · rintro _ ⟨t, rfl⟩
    have h := hbet (mem_range_self t)
    set τ : ℂ := fullTurn * n * I with hτ
    have hz : (deckBy n b).pos t - τ = b.pos t := by
      change b.pos t + τ - τ = b.pos t
      ring
    have eA : (deckBy n a).above = Homeomorph.addRight (-τ) ⁻¹' a.above := by
      ext z
      rw [mem_above_deckBy, mem_preimage, hτ, sub_eq_add_neg]
      rfl
    have eC : (deckBy n c).below = Homeomorph.addRight (-τ) ⁻¹' c.below := by
      ext z
      rw [mem_below_deckBy, mem_preimage, hτ, sub_eq_add_neg]
      rfl
    have hz' : Homeomorph.addRight (-τ) ((deckBy n b).pos t) = b.pos t := by
      rw [← hz, sub_eq_add_neg]
      rfl
    rw [eA, eC, ← Homeomorph.preimage_closure, ← Homeomorph.preimage_closure]
    exact ⟨mem_preimage.2 (hz' ▸ h.1), mem_preimage.2 (hz' ▸ h.2)⟩
  · have hpos : ∀ g : Passage, ((deckBy n g).project 0).pos = (g.project 0).pos := by
      intro g
      funext t
      change Complex.exp (deck n (g.pos t)) + 0 = Complex.exp (g.pos t) + 0
      rw [exp_deck]
    have hpiece : ∀ (g : Passage) (s t : ℝ),
        ((deckBy n g).project 0).piece s t = (g.project 0).piece s t := by
      intro g s t
      simp only [Passage.piece, hpos g]
    rintro ⟨s, hs', u, hu, t, ht, v, hv, h1, h2, h3⟩
    exact hsh ⟨s, hs', u, hu, t, ht, v, hv, h1, h2, by rwa [hpiece, hpiece] at h3⟩

/-- A common shift of the drivers is a deck translation of the sheets. -/
theorem sheets_addIndex (p : Seed) (θ : ℝ) (γ : Ray) (n j : ℤ) :
    sheets p θ (γ.addIndex n) j = deckBy n (sheets p θ γ j) := by
  have e : deck j ∘ Ray.logPath ⊤ (γ.addIndex n) = deck n ∘ (deck j ∘ Ray.logPath ⊤ γ) := by
    funext t
    simp only [Function.comp_apply, Lib.N27_1.TurnShift.logPath_addIndex]
    simp only [deck]
    ring
  change (⟨{t | Ray.live ⊤ γ t}, deck j ∘ Ray.logPath ⊤ (γ.addIndex n),
      logSecants {t | Ray.live ⊤ γ t} (deck j ∘ Ray.logPath ⊤ (γ.addIndex n)),
      -θ * p.σ - j * p.r⟩ : Passage) =
    ⟨{t | Ray.live ⊤ γ t}, deck n ∘ (deck j ∘ Ray.logPath ⊤ γ),
      logSecants {t | Ray.live ⊤ γ t} (deck j ∘ Ray.logPath ⊤ γ), -θ * p.σ - j * p.r⟩
  rw [e, logSecants_deck]

end IGBlueprint.Lib.N29_7
