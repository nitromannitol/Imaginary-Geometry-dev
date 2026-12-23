import IGBlueprint.Lib.N40_4FinClb
import IGBlueprint.Lib.N29_8Geo

/-!
# Node 40.4: a lens between two walls is upright for every line between them

`turn_open`: two ordered lines turn alike around a later point of the first one until a common point. `exists_trip`: the
stretch of a line between the two walls in a lens. `upright_between`: a lens which is calibrated on the two walls is upright
for this line (node 29.7 has this for a wall and its next sheet).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

attribute [local irreducible] pkArg

/-- **Two ordered lines turn alike around a later point of the first one until a common point.** -/
theorem turn_open {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s₀ s₁ t₀ : ℝ}
    (hs0 : 0 ≤ s₀) (hs : s₀ < s₁) (hs1 : s₁ ≤ 1) (ht0 : t₀ ∈ Icc (0 : ℝ) 1) (h : lineArc f s₀ = lineArc g t₀) :
    turn (lineArc f) 0 s₀ (lineArc f s₁) = turn (lineArc g) 0 t₀ (lineArc f s₁) := by
  have hs0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs.le.trans hs1⟩
  have hs1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hs.le, hs1⟩
  have ht1 : t₀ < 1 := by
    have := (contact_lt_iff hf hg hfg hs0I ht0 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ h
      (by rw [lineArc_one, lineArc_one])).1 (hs.trans_le hs1)
    exact this
  set S : Set ℂ := lineArc f '' Icc s₁ 1 ∪ (fun r : ℝ => (r : ℂ)) '' Ici 1 with hS
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union (1 : ℂ) ⟨1, ⟨hs1I.2, le_rfl⟩, lineArc_one⟩ ⟨1, mem_Ici.2 le_rfl, by simp⟩
      (isPreconnected_Icc.image _ ((lineArc_continuousOn hf).mono (Icc_subset_Icc hs1I.1 le_rfl)))
      (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
  have hSb : ¬ Bornology.IsBounded S := by
    intro hB
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hB
    have := hR ((max 1 (R + 1) : ℝ) : ℂ) (Or.inr ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith [le_max_right 1 (R + 1)]
  have hray : ∀ {k : ℝ → ℂ} {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ≠ 1 → lineArc k x ∉ (fun r : ℝ => (r : ℂ)) '' Ici 1 := by
    rintro k x hx hx1 ⟨r, hr, he⟩
    have hr : 1 ≤ r := hr
    rcases Icc_cases hx with rfl | rfl | h'
    · rw [lineArc_zero] at he
      have := congrArg Complex.re he
      simp at this; linarith
    · exact hx1 rfl
    · have h1 : lineArc k x ∈ Diam := lineArc_mem h'
      rw [← he] at h1
      have h2 : |r| + |(0 : ℝ)| < 1 := by simpa [Diam] using h1
      rw [abs_zero, add_zero, abs_of_pos (by linarith)] at h2
      linarith
  refine turn_eq_of_unbounded hs0 ht0.1 ((lineArc_continuousOn hf).mono (Icc_subset_Icc le_rfl hs0I.2))
    ((lineArc_continuousOn hg).mono (Icc_subset_Icc le_rfl ht0.2)) (by rw [lineArc_zero, lineArc_zero]) h hSc
    ?_ ?_ hSb (Or.inl ⟨s₁, ⟨le_rfl, hs1I.2⟩, rfl⟩)
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · have := lineArc_injOn hf ⟨hs1I.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hs0I.2⟩ he
      linarith [hy.1, hx.2]
    · exact hray ⟨hx.1, hx.2.trans hs0I.2⟩ (by linarith [hx.2]) hr
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · have h1 := (contact_lt_iff hf hg hfg hs0I ht0 ⟨hs1I.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans ht0.2⟩ h he).1
        (hs.trans_le hy.1)
      linarith [hx.2]
    · exact hray ⟨hx.1, hx.2.trans ht0.2⟩ (by linarith [hx.2]) hr

variable {a b c : Passage} {l : Lens} {e : PlaneRay}

/-- **The stretch of a line in a lens between two walls.** -/
theorem exists_trip (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos) (hl : l.incident a c) (he : b.pos = e.tipLog) :
    ∃ s₀ s₁ t₀' t₁' t₀ t₁ χ, Cell a.pos c.pos s₀ s₁ t₀' t₁' ∧ l.entry = pt (lineArc a.pos s₀) ∧
      l.exit = pt (lineArc a.pos s₁) ∧ t₀ < t₁ ∧ lineArc b.pos t₀ = lineArc a.pos s₀ ∧
      lineArc b.pos t₁ = lineArc a.pos s₁ ∧ Trip e l b t₀ t₁ χ (value ∘ (l.traversal b.packedLine).run) := by
  obtain ⟨s₀, s₁, t₀', t₁', h, hen, hex, hroom⟩ := cell_of_incident ha hC (h1.trans h2) hl
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hσ, e0, e1⟩ := h.exists_times ha hb hC h1 h2
  obtain ⟨hL, -⟩ := exists_walls (l := l) ha hC hl.1 hl.2.2
  have hcl : closure l.room = pt '' closure (InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀ s₁ t₀' t₁')) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  have hen' : l.entry = pt (lineArc b.pos σ₀) := by rw [hen, e0]
  have hex' : l.exit = pt (lineArc b.pos σ₁) := by rw [hex, e1]
  have hin : ∀ t ∈ Icc σ₀ σ₁, pt (lineArc b.pos t) ∈ closure l.room := fun t ht => by
    rw [hcl]; exact mem_image_of_mem _ (h.times_mem ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 ht)
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, pt (lineArc b.pos t) ∈ closure l.room → t ∈ Icc σ₀ σ₁ := fun t ht hm => by
    rw [hcl] at hm
    obtain ⟨w, hw, hwe⟩ := hm
    exact h.mem_times ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 ht (OnePoint.coe_injective hwe ▸ hw)
  obtain ⟨χ, hχ⟩ := exists_trav hl.1 hb hσ₀ hσ₁ hσ hen' hex' hin
  exact ⟨s₀, s₁, t₀', t₁', σ₀, σ₁, χ, h, hen, hex, hσ, e0, e1,
    hb, he, hL, hl.1, hσ₀.1, hσ₁.2, hen', hex', hback, hχ⟩

/-- **A lens which is calibrated on the two walls is upright for a line between them.** -/
theorem upright_between (ha : LineP a) (hb : LineP b) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos) (hl : l.incident a c) (he : b.pos = e.tipLog)
    (hcal : l.agrees a .right) : l.upright b b.packedLine := by
  obtain ⟨s₀, s₁, t₀', t₁', t₀, t₁, χ, hcell, hen, hex, ht, e₀, e₁, hT⟩ := exists_trip ha.line hb.line hC h1 h2 hl he
  obtain ⟨hL, τ, σ, hW⟩ := exists_walls (l := l) ha.line hC hl.1 hl.2.2
  have hTu := hl.1.2.2.2.2
  have hχ := hT.trav
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hT.t0, ht.le.trans hT.t1⟩
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hT.t0.trans ht.le, hT.t1⟩
  set ρ : ℝ → ℂ := value ∘ (l.traversal b.packedLine).run with hρ
  have hends := exists_ends hl.1 hL hen hex
  have hPQ : lineArc a.pos s₀ ≠ lineArc a.pos s₁ := fun h =>
    hcell.slt.ne (lineArc_injOn ha.line hcell.s0I hcell.s1I h)
  obtain ⟨m, hm⟩ := exists_limit_ends hTu hL.cont hL.inj hends hPQ
  have hτ : ∀ x > 0, l.liftMap (((1 : ℝ) * x : ℝ) : ℂ) = a.pos (τ x) := fun x hx => by rw [one_mul]; exact hW.right x hx
  have hn : ∀ x y : ℝ, 0 < x → x < y →
      l.turn (((1 : ℝ) * x : ℝ) : ℂ) (((1 : ℝ) * y : ℝ) : ℂ) + (((1 : ℝ) : ℝ) : ℂ).arg = logSecants univ a.pos (τ x) (τ y) + 0 := by
    intro x y hx hxy
    have hy := hx.trans hxy
    have h3 := hcal (τ x) (by rw [ha.I]; trivial) (τ y) (by rw [ha.I]; trivial) ((hW.rm.lt_iff_lt hx hy).2 hxy)
      x (mem_ray.1.2 hx) y (mem_ray.1.2 hy) (hW.right x hx) (hW.right y hy)
    rw [ha.arg] at h3
    rw [h3, one_mul, one_mul, ofReal_one, Complex.arg_one]; simp [Side.select]
  obtain ⟨q, hq1, hq2⟩ := exists_between hcell.slt
  obtain ⟨M, hM1, hM2⟩ := exists_between hq2
  have hq0 : 0 < q := hcell.s0.trans_lt hq1
  have hM' : M < 1 := hM2.trans_le hcell.s1
  obtain ⟨K, hK⟩ := exists_rect ha.line hq0 hM1 hM'
  have v1 := side_value ha.line (Or.inl rfl) hτ hn hcell.s0 hcell.s1 hends hm hq0 hM1 hM' hq1 hM2 hK
  rw [add_zero] at v1
  obtain ⟨q', hq1', hq2'⟩ := exists_between ht
  obtain ⟨M', hM1', hM2'⟩ := exists_between hq2'
  have hq0' : 0 < q' := ht₀.1.trans_lt hq1'
  have hM'' : M' < 1 := hM2'.trans_le ht₁.2
  obtain ⟨K', hK'⟩ := exists_rect hb.line hq0' hM1' hM''
  have v2 : K' (t₀, t₁) = m := by
    rw [hK'.turn hb.line hq0' hM1' hM'' ⟨ht₀.1, hq1'.le⟩ ⟨hM2'.le, ht₁.2⟩, e₁,
      ← turn_open ha.line hb.line h1 hcell.s0 hcell.slt hcell.s1 ht₀ e₀.symm,
      ← hK.turn ha.line hq0 hM1 hM' ⟨hcell.s0, hq1.le⟩ ⟨hM2.le, hcell.s1⟩, v1]
  have hρi : InjOn ρ (Ico 0 1) := by
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hχI : ∀ u ∈ Ioo (0 : ℝ) 1, χ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨ht₀.1.trans_lt (hχ.zero ▸ hχ.mono m0 (Ioo_subset_Icc_self hu) hu.1),
        (hχ.one ▸ hχ.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁.2⟩
    have h0 : ∀ u ∈ Ico (0 : ℝ) 1, ρ u = 0 → u = 0 := fun u hu h => by
      by_contra hne
      exact (hχ.mem u ⟨lt_of_le_of_ne hu.1 (Ne.symm hne), hu.2⟩).2 h
    intro u hu v hv he
    rcases hu.1.eq_or_lt with h | h
    · subst h; rw [hχ.start] at he; exact (h0 v hv he.symm).symm
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'; rw [hχ.start] at he; exact h0 u hu he
    have h1 := (hχ.lift u ⟨h, hu.2⟩).symm.trans ((congrArg l.liftMap he).trans (hχ.lift v ⟨h', hv.2⟩))
    exact hχ.mono.injOn (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)
      (lt_strictMono.injOn (hχI u ⟨h, hu.2⟩) (hχI v ⟨h', hv.2⟩) (hb.line.inj h1))
  have hspec := Classical.epsilon_spec (N27_4Fin.exists_secants hχ.path hρi fun t ht => by
    rw [hχ.start, sub_zero]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hχ.start]; simp
    · exact mem_clH.1 (hχ.mem t ⟨h, ht.2⟩).1)
  have main := trav_value hb.line rfl hTu ht₀.1 ht₁.2 hχ hspec.1 hspec.2 hm hq0' hM1' hM'' hq1' hM2' hK' v2
  intro u hu v hv huv s _ t _ _ hs hst
  have hu : u ∈ Ioo (0 : ℝ) 1 := hu
  have hv : v ∈ Ioo (0 : ℝ) 1 := hv
  have h1 : s = lt (χ u) := hb.line.inj (hs.trans (hχ.lift u hu))
  have h2 : t = lt (χ v) := hb.line.inj (hst.trans (hχ.lift v hv))
  have h3 := main u v hu.1 huv hv.2
  rw [← h1, ← h2] at h3
  rw [hb.arg, h3]
  rfl

end IGBlueprint.Lib.N40_4Fin
