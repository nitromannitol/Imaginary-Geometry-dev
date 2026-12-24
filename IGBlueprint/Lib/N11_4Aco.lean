import IGBlueprint.Lib.N11_4AcoChg

/-!
# Node 11.4, `AccessOrder`: the accesses keep their order

`accessOrder : AccessOrder`. Two points `x < x'` of the line, seen from one connected part of `Z`.
* If one of them is over the inner part of a flank, the points of the line over the rest are on one side of it (`Sit.apart`), for both charts, and
  a point which is a little further on the flank tells which side it is (`Two.flank`).
* If both are over the hanging set with its end, the change of the chart is strictly increasing between them (`Two.fill`, `exists_line`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Aco

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {a b : ChordData} {c d : Side → Curve} {U V K : Set Sph} {e g : Sph} {Z : Region}

/-- `y` is the value of the change of the chart at `x`. -/
def Goes (a b : ChordData) (x y : ℝ) : Prop :=
  b.f (realPt y) = a.f (realPt x) ∧ Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] (realPt x)) (𝓝 (realPt y))

theorem Goes.uniq {x y y' : ℝ} (h1 : Goes a b x y) (h2 : Goes a b x y') : y = y' := by
  have : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem x)
  exact N7_3Fin.realPt_inj (tendsto_nhds_unique h1.2 h2.2)

/-- The value seen from a part `O` of the half plane. -/
theorem Goes.seen {O : Set ℂ} (hO : O ⊆ H) {x y y' : ℝ} (h1 : Goes a b x y) (nx : (𝓝[O] (x : ℂ)).NeBot)
    (tx : Tendsto (localCoord (InverseOn b.f half ∘ a.f)) (𝓝[O] (x : ℂ)) (𝓝 (y' : ℂ))) : y' = y := by
  have h2 : Tendsto pt (𝓝[O] (x : ℂ)) (𝓝[half] (realPt x)) := tendsto_nhdsWithin_iff.2
    ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hO hz, rfl⟩⟩
  have h3 : Tendsto (localCoord (InverseOn b.f half ∘ a.f)) (𝓝[O] (x : ℂ)) (𝓝 (value (realPt y))) :=
    (show Tendsto value (𝓝 (realPt y)) (𝓝 (value (realPt y))) from N1_1.continuousAt_value _).comp (h1.2.comp h2)
  exact Complex.ofReal_injective (tendsto_nhds_unique tx h3)

namespace Two
variable (h : Two a b c d U V K e g Z)
include h

theorem line {α β : ℝ} (hI : ∀ x ∈ Ioo α β, Good a b x) : ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo α β) ∧ ∀ x ∈ Ioo α β, Goes a b x (ψ x) :=
  exists_line h.A.good h.B.good h.goal_ne hI

/-- The change of the chart near a point over `Z`. -/
theorem loc {x : ℝ} (hx : a.f (realPt x) ∈ Z) : ∃ ε > 0, (∀ t ∈ Ioo (x - ε) (x + ε), a.f (realPt t) ∈ Z) ∧
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo (x - ε) (x + ε)) ∧ ∀ t ∈ Ioo (x - ε) (x + ε), Goes a b t (ψ t) := by
  obtain ⟨ε, hε, h1⟩ := h.ball_Z hx
  exact ⟨ε, hε, h1, h.line fun t ht => h.near (h1 t ht)⟩

/-- **A point over the inner part of a flank**: the points off the first part of the flank keep their side. -/
theorem flank {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {x u y v : ℝ} (hx : a.f (realPt x) = fl g c s τ) (xZ : a.f (realPt x) ∈ Z) (uZ : a.f (realPt u) ∈ Z)
    (hu : a.f (realPt u) ∉ fl g c s '' Icc 0 τ) (gx : Goes a b x y) (gu : b.f (realPt v) = a.f (realPt u)) : (x < u → y < v) ∧ (u < x → v < y) := by
  obtain ⟨ε, hε, near, ψ, mono, hψ⟩ := h.loc xZ
  have mx : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have yx : ψ x = y := (hψ x mx).uniq gx
  obtain ⟨x₁, m1, τ₁, hτ₁, h1⟩ := h.A.further hτ hx hε
  obtain ⟨-, i1, -, -, -⟩ := fl_facts h.A.bet h.A.ends s
  obtain ⟨-, i2, -, -, -⟩ := fl_facts h.B.bet h.B.ends s
  obtain ⟨σ, σm, σs, σ1, σ2⟩ := fl_match (h.same s) g
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have τI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have τI₁ : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨(hτ.1.trans hτ₁.1).le, hτ₁.2.le⟩
  have hσ : σ τ ∈ Ioo (0 : ℝ) 1 := ⟨(σm z).1.trans_lt (σs z τI hτ.1), (σs τI o hτ.2).trans_le (σm o).2⟩
  have sub : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ.2.le
  have sub' : Icc 0 (σ τ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hσ.2.le
  -- in the first chart
  have n1 : a.f (realPt x₁) ∉ fl g c s '' Icc 0 τ := by
    rintro ⟨t, ht, k⟩
    have := i1 (sub ht) τI₁ (k.trans h1); linarith [ht.2, hτ₁.1]
  -- in the second chart
  have ey : b.f (realPt y) = fl g d s (σ τ) := by rw [gx.1, σ1 τ τI (hx ▸ xZ), hx]
  have ey₁ : b.f (realPt (ψ x₁)) = fl g d s (σ τ₁) := by rw [(hψ x₁ m1).1, σ1 τ₁ τI₁ (h1 ▸ near x₁ m1), h1]
  have n2 : b.f (realPt (ψ x₁)) ∉ fl g d s '' Icc 0 (σ τ) := by
    rintro ⟨t, ht, k⟩
    have := i2 (sub' ht) (σm τI₁) (k.trans ey₁); linarith [ht.2, σs τI τI₁ hτ₁.1]
  have nv : b.f (realPt v) ∉ fl g d s '' Icc 0 (σ τ) := by
    rintro ⟨t, ht, k⟩
    obtain ⟨τ', hτ', k1, k2⟩ := σ2 t (sub' ht) (by rw [k, gu]; exact uZ)
    exact hu ⟨τ', ⟨hτ'.1, (σs.le_iff_le hτ' τI).1 (k1 ▸ ht.2)⟩, by rw [k2, k, gu]⟩
  have hne : v ≠ y := fun k => nv (by rw [k, ey]; exact mem_image_of_mem _ ⟨hσ.1.le, le_rfl⟩)
  have hne₁ : x₁ ≠ x := fun k => n1 (by rw [k, hx]; exact mem_image_of_mem _ ⟨hτ.1.le, le_rfl⟩)
  constructor
  · intro hxu
    have h2 : x < x₁ := (lt_or_gt_of_ne hne₁).resolve_left fun k => h.A.apart hτ hx n1 hu k hxu
    have h3 : y < ψ x₁ := yx ▸ mono mx m1 h2
    exact (lt_or_gt_of_ne hne).resolve_left fun k => h.B.apart hσ ey nv n2 k h3
  · intro hux
    have h2 : x₁ < x := (lt_or_gt_of_ne hne₁).resolve_right fun k => h.A.apart hτ hx hu n1 hux k
    have h3 : ψ x₁ < y := yx ▸ mono m1 mx h2
    exact (lt_or_gt_of_ne hne).resolve_right fun k => h.B.apart hσ ey n2 nv h3 k

theorem order : N11_4Rdm2.InOrder a b Z := by
  intro O hO hOZ x x' y y' hx hx' nx nx' tx tx' hxx
  have OH : O ⊆ H := fun z hz => (hOZ hz).1
  have go : ∀ x y : ℝ, a.f (realPt x) ∈ Z → (𝓝[O] (x : ℂ)).NeBot → Tendsto (localCoord (InverseOn b.f half ∘ a.f)) (𝓝[O] (x : ℂ)) (𝓝 (y : ℂ)) → Goes a b x y := fun x y hx nx tx => by
    obtain ⟨ε, hε, -, ψ, -, hψ⟩ := h.loc hx
    have h1 := hψ x ⟨by linarith, by linarith⟩
    exact (h1.seen OH nx tx) ▸ h1
  have gx := go x y hx nx tx
  have gx' := go x' y' hx' nx' tx'
  have offK : ∀ {s : Side} {τ : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → ∀ q ∈ insert e K, q ∉ fl g c s '' Icc 0 τ := by
    rintro s τ hτ q hq ⟨t, ht, rfl⟩
    obtain ⟨-, i1, -, a1, -⟩ := fl_facts h.A.bet h.A.ends s
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hτ.2.le⟩
    have := i1 ht' ⟨zero_le_one, le_rfl⟩ ((h.A.K_cur hq (h.A.fl_cur s ht')).trans a1.symm)
    linarith [ht.2, hτ.2]
  by_cases hK : a.f (realPt x) ∈ insert e K
  · by_cases hK' : a.f (realPt x') ∈ insert e K
    · obtain ⟨ε, hε, n1⟩ := h.ball_Z hx
      obtain ⟨ε', hε', n2⟩ := h.ball_Z hx'
      obtain ⟨ψ, mono, hψ⟩ := h.line (α := x - ε) (β := x' + ε') fun t ht => by
        by_cases k1 : t < x + ε
        · exact h.near (n1 t ⟨ht.1, k1⟩)
        by_cases k2 : x' - ε' < t
        · exact h.near (n2 t ⟨k2, ht.2⟩)
        exact h.fill hO hOZ hx hx' nx nx' hK hK' (by linarith) (by linarith)
      have m1 : x ∈ Ioo (x - ε) (x' + ε') := ⟨by linarith, by linarith⟩
      have m2 : x' ∈ Ioo (x - ε) (x' + ε') := ⟨by linarith, by linarith⟩
      rw [gx.uniq (hψ x m1), gx'.uniq (hψ x' m2)]
      exact mono m1 m2 hxx
    · obtain ⟨s, τ, hτ, k⟩ := h.A.place hK'
      exact (h.flank hτ k.symm hx' hx (offK hτ _ hK) gx' gx.1).2 hxx
  · obtain ⟨s, τ, hτ, k⟩ := h.A.place hK
    by_cases hF : a.f (realPt x') ∈ fl g c s '' Icc 0 τ
    · obtain ⟨τ', hτ', k'⟩ := hF
      obtain ⟨-, i1, a0, -, -⟩ := fl_facts h.A.bet h.A.ends s
      have τI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
      have h0 : 0 < τ' := hτ'.1.lt_of_ne fun k1 => h.A.not_goal x' (by rw [← k', ← k1, a0])
      have h1 : τ' < τ := hτ'.2.lt_of_ne fun k1 => hxx.ne (N7_3Fin.realPt_inj (h.A.uniq (h.A.fl_cur s τI) (fun k2 => hK (Or.inl (k ▸ k2)))
        (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem x') k.symm (by rw [← k', k1])))
      refine (h.flank ⟨h0, h1.trans hτ.2⟩ k'.symm hx' hx ?_ gx' gx.1).2 hxx
      rintro ⟨t, ht, k1⟩
      have := i1 ⟨ht.1, ht.2.trans (h1.le.trans hτ.2.le)⟩ τI (k1.trans k.symm)
      linarith [ht.2]
    · exact (h.flank hτ k.symm hx hx' hF gx gx'.1).1 hxx

end Two

/-- **The accesses keep their order.** -/
theorem accessOrder : AccessOrder := by
  intro a b c d U V K e g Z ha hb hZ he hc hd hK hKU hKV ra rb ga gb hm
  exact Two.order ⟨⟨hc, ha, he, hK, hKU, ra, ga⟩, ⟨hd, hb, he, hK, hKV, rb, gb⟩, hZ, hm⟩

end IGBlueprint.Lib.N11_4Aco
