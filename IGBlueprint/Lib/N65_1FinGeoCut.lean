import IGBlueprint.Lib.N65_1FinGeoTim

/-!
# Node 65.1, `GeoStep`: the first points of the rational disks (`cuts_core`)

In an interval of real points before `y₀` take a point `y` with an image in the open half-plane, and rational points `α' < y < β'`. A rational disk close to the
image of `y` misses the front until the time of the end of `[α', β']` which comes first. The first time of the front in the disk is then the time of the first
point of `[α', β']` over the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Flow)
open QuantumZipper (Hbar)

/-- A rational disk between a point and an open set. -/
theorem exists_disk {O : Set ℂ} (hO : IsOpen O) {v : ℂ} (hv : v ∈ O) : ∃ m : ℚ × ℚ × ℚ,
    v ∈ closedBall ((m.1 : ℂ) + (m.2.1 : ℂ) * Complex.I) (m.2.2 : ℝ) ∧ closedBall ((m.1 : ℂ) + (m.2.1 : ℂ) * Complex.I) (m.2.2 : ℝ) ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show v.re < v.re + ε / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show v.im < v.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist v ((a : ℂ) + (b : ℂ) * Complex.I) ≤ ε / 4 := by
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (v - ((a : ℂ) + (b : ℂ) * Complex.I)).re = v.re - a := by simp
    have h2 : (v - ((a : ℂ) + (b : ℂ) * Complex.I)).im = v.im - b := by simp
    rw [h1, h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  refine ⟨(a, b, r), hd.trans hr1.le, fun z hz => hb ?_⟩
  have h3 : dist z ((a : ℂ) + (b : ℂ) * Complex.I) ≤ r := hz
  have := dist_triangle_right z v ((a : ℂ) + (b : ℂ) * Complex.I)
  rw [mem_ball]; linarith

variable {d : Fusion} {c : Candidate} {y₀ ρ₀ T₁ : ℝ} {τ : ℝ → ℝ}

theorem geo_disk_closed (m : ℚ × ℚ × ℚ) : IsClosed (disk m) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- **The entry is the first point over the disk.** -/
theorem entry_spec (hc : Continuous fun y : ℝ => outChart d (realPt y)) {m : ℚ × ℚ × ℚ} {α β : ℚ} (h : (hits d m α β).Nonempty) :
    entry d m α β ∈ hits d m α β ∧ ∀ y ∈ hits d m α β, (Fusion.side d).sign * y ≤ (Fusion.side d).sign * entry d m α β := by
  have h1 : IsCompact (hits d m α β) := isCompact_Icc.inter_right ((geo_disk_closed m).preimage hc)
  unfold entry
  cases Fusion.side d
  · refine ⟨h1.sInf_mem h, fun y hy => ?_⟩
    have := csInf_le h1.bddBelow hy
    show (-1 : ℝ) * y ≤ -1 * sInf (hits d m α β); linarith
  · refine ⟨h1.sSup_mem h, fun y hy => ?_⟩
    have := le_csSup h1.bddAbove hy
    show (1 : ℝ) * y ≤ 1 * sSup (hits d m α β); linarith

/-- **The cuts next to `y₀`.** -/
theorem cuts_core {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S : Curve} {F : SphereMap}
    {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {κ : ℝ → ℝ≥0}
    (hF : N60_3Fin.Fused d) (h0 : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ pt 0) (hd : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half)
    (h : Flow k C b i r g S (c.front d.K d.w d.g (Fusion.side d)) 0 T₁ F q w l f θ (str d c) κ) (hT₁ : T₁ ≤ 1)
    (hpl : ∀ z ∈ Hbar, place d c (pt z) = pt (f z)) (hA : (c.front d.K d.w d.g (Fusion.side d)).Simple)
    (hf : Face (c.front d.K d.w d.g (Fusion.side d)) (localCoord (outChart d)) (Fusion.side d) τ y₀ ρ₀ T₁) {α β : ℝ} (hαβ : α < β)
    (hP : Ioo α β ⊆ Prior d y₀ ρ₀) : ∃ ξ ∈ Ioo α β ∩ Entries d, ∃ m, κ (τ ξ) < κ (τ y₀) ∧ IsCut d c m (κ (τ ξ)) := by
  set A := c.front d.K d.w d.g (Fusion.side d) with hAd
  set σ := Fusion.side d with hσ
  have hlt1 : ∀ {t}, t < T₁ → t < 1 := fun h => h.trans_le hT₁
  have hrun : ∀ y : ℝ, |y - y₀| < ρ₀ → τ y ∈ Ioo 0 T₁ ∧ A.run (τ y) = outChart d (realPt y) := fun y hy =>
    ⟨(hf.time y hy).1, (hf.time y hy).2.trans (out_pt hF h0 (N59_1Fin.real_mem y)).symm⟩
  have hc : Continuous fun y : ℝ => outChart d (realPt y) := N17_2Rev.continuous_exchange.comp (N60_3Fin.bdry_cont hF)
  have hplace : ∀ {t}, t ∈ Icc 0 T₁ → t < 1 → place d c (pt ((str d c).η (κ t))) = A.run t := fun ht ht1 => by
    rw [hpl _ (N63_6Fin.eta_bar h.ok.reg _)]; exact (flow_run h ht ht1).symm
  -- the point and the rational interval
  obtain ⟨y, hy, hyh⟩ := hd α β hαβ
  have hyh' : outChart d (realPt y) ∈ half := N47_2Fin.turn_exchange.maps hyh
  obtain ⟨α', ha1, ha2⟩ := exists_rat_btwn hy.1
  obtain ⟨β', hb1, hb2⟩ := exists_rat_btwn hy.2
  have hsub : Icc (α' : ℝ) β' ⊆ Ioo α β := fun x hx => ⟨ha1.trans_le hx.1, hx.2.trans_lt hb2⟩
  have hnear : ∀ {x : ℝ}, x ∈ Icc (α' : ℝ) β' → |x - y₀| < ρ₀ ∧ 0 < σ.sign * (x - y₀) := fun hx => ⟨(hP (hsub hx)).2, (hP (hsub hx)).1⟩
  have hyI : y ∈ Icc (α' : ℝ) β' := ⟨ha2.le, hb1.le⟩
  -- the end which comes first
  obtain ⟨e, heI, hey, hemax⟩ : ∃ e ∈ Icc (α' : ℝ) β', σ.sign * y < σ.sign * e ∧ ∀ x ∈ Icc (α' : ℝ) β', σ.sign * x ≤ σ.sign * e := by
    cases σ <;> simp only [Side.sign]
    · exact ⟨α', ⟨le_rfl, (ha2.trans hb1).le⟩, by linarith, fun x hx => by linarith [hx.1]⟩
    · exact ⟨β', ⟨(ha2.trans hb1).le, le_rfl⟩, by linarith, fun x hx => by linarith [hx.2]⟩
  have hey' : τ e < τ y := hf.anti y e (hnear hyI).1 (hnear heI).1 hey
  obtain ⟨hy1, hy2⟩ := hrun y (hnear hyI).1
  obtain ⟨he1, he2⟩ := hrun e (hnear heI).1
  -- the disk
  have hK : IsClosed (A.run '' Icc 0 (τ e)) := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
  obtain ⟨v, hv, hve⟩ := hyh'
  have hvK : pt v ∉ A.run '' Icc 0 (τ e) := by
    rintro ⟨t, ht, e1⟩
    rw [hve, ← hy2] at e1
    have := hA ⟨ht.1, (ht.2.trans_lt (hey'.trans (hlt1 hy1.2))).le⟩ ⟨hy1.1.le, (hlt1 hy1.2).le⟩ e1
    linarith [ht.2]
  obtain ⟨m, hm1, hm2⟩ := exists_disk (O := H ∩ pt ⁻¹' (A.run '' Icc 0 (τ e))ᶜ)
    (N59_2Fin.isOpen_uh.inter (hK.isOpen_compl.preimage OnePoint.continuous_coe)) ⟨hv, hvK⟩
  have hmh : disk m ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, (hm2 hz).1, rfl⟩
  have hmK : ∀ t ∈ Icc 0 (τ e), A.run t ∉ disk m := by
    rintro t ht ⟨z, hz, e1⟩; exact (hm2 hz).2 ⟨t, ht, e1.symm⟩
  have hne : (hits d m α' β').Nonempty := ⟨y, hyI, hve ▸ ⟨v, hm1, rfl⟩⟩
  obtain ⟨⟨hξI, hξm⟩, hξmax⟩ := entry_spec hc hne
  set ξ := entry d m α' β' with hξ
  obtain ⟨hξ1, hξ2⟩ := hrun ξ (hnear hξI).1
  have hξIc : τ ξ ∈ Icc 0 T₁ := ⟨hξ1.1.le, hξ1.2.le⟩
  have hy₀ : |y₀ - y₀| < ρ₀ := by rw [sub_self, abs_zero]; exact hf.rho
  obtain ⟨z1, z2⟩ := hrun y₀ hy₀
  have hτ : τ ξ < τ y₀ := hf.anti y₀ ξ hy₀ (hnear hξI).1 (by have := (hnear hξI).2; rw [mul_sub] at this; linarith)
  refine ⟨ξ, ⟨hsub hξI, m, α', β', hne, rfl⟩, m, h.clk.mono _ hξIc _ ⟨z1.1.le, z1.2.le⟩ hτ (hlt1 z1.2), h.clk.pos ⟨hξ1.1, hξ1.2.le⟩ (hlt1 hξ1.2), ⟨?_, ?_⟩, ?_⟩
  · show place d c (pt ((str d c).η (κ (τ ξ)))) ∈ disk m
    rw [hplace hξIc (hlt1 hξ1.2), hξ2]; exact hξm
  · intro s hs
    by_contra hcon
    have hsl : s < κ (τ ξ) := not_le.1 hcon
    obtain ⟨t, ht, rfl⟩ := h.clk.surj s ((ENNReal.coe_lt_coe.2 hsl).trans (h.clk.lt _ ⟨hξ1.1.le, hξ1.2⟩))
    have htI : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.le⟩
    have htξ : t < τ ξ := h.clk.inv htI hξIc (hlt1 ht.2) hsl
    have htm : A.run t ∈ disk m := by rw [← hplace htI (hlt1 ht.2)]; exact hs
    have hte : τ e < t := not_le.1 fun hle => hmK t ⟨ht.1, hle⟩ htm
    have hcI : ∀ {x}, x ∈ uIcc e ξ → x ∈ Icc (α' : ℝ) β' := fun hx => (convex_Icc (α' : ℝ) β').ordConnected.uIcc_subset heI hξI hx
    have hcon : ContinuousOn τ (uIcc e ξ) := hf.tcont.mono fun x hx => by
      have := abs_lt.1 (hnear (hcI hx)).1; constructor <;> linarith
    obtain ⟨x, hx, hxt⟩ : ∃ x ∈ uIcc e ξ, τ x = t := intermediate_value_uIcc hcon (by rw [uIcc_of_le (hte.trans htξ).le]; exact ⟨hte.le, htξ.le⟩)
    have hxI := hcI hx
    have hxh : x ∈ hits d m α' β' := ⟨hxI, by rw [← (hrun x (hnear hxI).1).2, hxt]; exact htm⟩
    rcases (hξmax x hxh).lt_or_eq with h1 | h1
    · have := hf.anti x ξ (hnear hxI).1 (hnear hξI).1 h1; linarith
    · rw [mul_left_cancel₀ (N7_3Fin.sign_ne σ) h1] at hxt; linarith
  · rcases (show (0:ℝ) ≤ ((str d c).η (κ (τ ξ))).im from N63_6Fin.eta_bar h.ok.reg _).eq_or_lt with h1 | h1
    · obtain ⟨s, x, -, v', -, e1, -⟩ := h.hit_real ⟨hξ1.1, hξ1.2.le⟩ (hlt1 hξ1.2) h1.symm
      have h2 : A.run (τ ξ) ∈ half := by rw [hξ2]; exact hmh hξm
      rw [e1] at h2; exact absurd h2 (N59_1Fin.real_not_half v')
    · exact h1

end IGBlueprint.Lib.N65_1Fin
