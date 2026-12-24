import IGBlueprint.Lib.N69_2FinBnkMsp

/-!
# Node 69.2, `BankStep`: two walks in two planes go on together at a common real point

`line_mov`: segments of the real line correspond. **`mov_spot`**: a walk `A` of 65.4 (`Spot`) and a walk `B` of 59.1 (`Track`) which arrive together at a real point, on the
same side of their roots, with the same readings after this point, go on together: along the line, or as flow lines from common restarts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {Ψ : SphereMap} {x y ρ k : ℝ} {A B : Curve} {t v : ℝ} {gA gB : HField}

theorem real_ball {x y ρ : ℝ} (h : |x - y| < ρ) : (x : ℂ) ∈ ball (y : ℂ) ρ := by
  rwa [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem Mov.rcont (hM : Mov M η y ρ) {x : ℝ} (hx : (x : ℂ) ∈ ball (y : ℂ) ρ) : ContinuousAt (fun z : ℝ => (M z).re) x :=
  Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun z : ℝ => (z : ℂ)) (hM.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)) Complex.continuous_ofReal.continuousAt)

/-- **Segments of the real line correspond.** -/
theorem line_mov (gl : Glo M Ψ y ρ) (hM : Mov M η y ρ) (hρ : 0 < ρ) (h : x ≠ y) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ) :
    linePiece y x = (linePiece (M y).re (M x).re).map Ψ := by
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hseg : ∀ z ∈ uIcc y x, (z : ℂ) ∈ ball (y : ℂ) ρ := fun z hz => by
    refine real_ball ?_
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
    exact (abs_sub_left_of_mem_uIcc hz).trans_lt hx
  have hmono : StrictMonoOn (fun z : ℝ => (M z).re) (uIcc y x) := fun a ha b hb hab => hM.mono a b (hseg a ha) (hseg b hb) hab
  have hne : (M y).re ≠ (M x).re := fun e => h (hmono.injOn right_mem_uIcc left_mem_uIcc e.symm)
  obtain ⟨s1, b1⟩ := line_simple h.symm
  obtain ⟨s2, b2⟩ := line_simple hne
  have hc : ContinuousOn (fun z : ℝ => (M z).re) (uIcc y x) := fun z hz => (hM.rcont (hseg z hz)).continuousWithinAt
  have hb : ∀ z ∈ uIcc y x, Ψ (realPt (M z).re) = realPt z := fun z hz => by
    have h1 := gl.back z (hseg z hz)
    rwa [hM.eq (hseg z hz)] at h1
  refine N44_1Fin.BacAux.simple_same s1 (N67_1Fin.simple_map s2 gl.cont gl.inj) ?_ ?_
  · rw [trF gl.cont, N62_7Fin.Slit.line_trace, N62_7Fin.Slit.line_trace, image_image]
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hmono.monotoneOn.mapsTo_uIcc hz, hb z hz⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc hc hw
      exact ⟨z, hz, (hb z hz).symm⟩
  · refine b1.trans (Eq.trans ?_ (N67_1Fin.map_ends gl.cont.continuousOn).1.symm)
    rw [show (linePiece (M y).re (M x).re).run 0 = _ from b2]
    exact (hb y left_mem_uIcc).symm

theorem Mov.near (hM : Mov M η y ρ) (hρ : 0 < ρ) (σ : Side) :
    Tendsto (fun x : ℝ => (M x).re) (𝓝[{x | 0 < σ.sign * (x - y)}] y) (𝓝[{x | 0 < σ.sign * (x - (M y).re)}] (M y).re) := by
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  refine tendsto_nhdsWithin_iff.2 ⟨(hM.rcont hyb).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hρ)] with z hz hz'
  exact hM.side (real_ball hz') hyb hz

variable {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {S S' : Curve} {r r' φ φ' : ℝ} {σ : Side} {bA bB : Steps}

/-- **Two walks which arrive together at a real point go on together.** -/
theorem mov_spot (hk : 0 < k) (hC : Loaded k C G Q E) (hρ : 0 < ρ) (hM : Mov M η y ρ) (gl : Glo M Ψ y ρ) (hA : Spot C k φ bA gA r S A σ t y)
    (hB : Track C k φ' bB gB r' S' B) (hv : v ∈ Ioo (0 : ℝ) 1) (hr' : 0 < σ.sign * ((M y).re - r')) (hg : Seen k M η y ρ gA gB)
    (hch : y ∈ bA.changes ↔ (M y).re ∈ bB.changes)
    (hread : ∀ᶠ x in 𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y, bA.reading k φ σ x = bB.reading k φ' σ (M x).re) (hm : MeetF Ψ A B t v) : AheadF Ψ A B t v := by
  have ht := hA.time
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hy' : B.run v = realPt (M y).re := gl.real hM hyb ((runF hm gl.cont).symm.trans hA.real)
  have hoff : realPt (M y).re ∉ S'.trace := hy' ▸ hB.off v hv
  have := N67_1Fin.side_bot σ y
  have hnr := hM.near hρ σ
  have habs : ∀ v : ℝ, v ≤ -2 → ¬ -2 < v := fun v h1 h2 => absurd h1 (not_le.2 h2)
  have toA : ∀ {P : ℝ → Prop}, Near bB k φ' σ (M y).re P → Near bA k φ σ y P := fun {P} h => by
    have h1 := hnr.eventually h
    show ∀ᶠ x in _, _
    filter_upwards [h1, hread] with x h2 h3
    rw [h3]; exact h2
  rcases hA.go with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2, l3⟩ <;> rcases hB.go v hv _ hy' σ hr' with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2, m3⟩
  · -- both go on along the line
    have c1 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, 0 < σ.sign * (y₁ - x) := by
      have : ContinuousAt (fun x => σ.sign * (y₁ - x)) y := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds hy₁))
    have c2 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - (M y).re)}] (M y).re, 0 < σ.sign * (x - (M y).re) ∧ 0 < σ.sign * (y₂ - x) := by
      have : ContinuousAt (fun x => σ.sign * (y₂ - x)) (M y).re := by fun_prop
      exact eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (this.eventually (lt_mem_nhds hy₂)))
    obtain ⟨x, ⟨h1, h2, h3⟩, h4, h5⟩ := ((c1.and (hnr.eventually c2)).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds y hρ)))).exists
    obtain ⟨q, hq, e1⟩ := l2 x h4 h1.le
    obtain ⟨p, hp, e2⟩ := m2 (M x).re h2 h3.le
    refine ⟨q, hq, p, hp, ?_⟩
    have h4 : 0 < σ.sign * (x - y) := h4
    rw [e1, e2, line_mov gl hM hρ (fun h => by rw [h, sub_self, mul_zero] at h4; exact lt_irrefl _ h4) (real_ball h5)]
  · exact (near_absurd habs l1 (toA m1)).elim
  · exact (near_absurd habs (toA m1) l1).elim
  -- both go on as flow lines
  refine mov_flow hk hC hA.simple hB.simple ht hv hρ hM gl hm hA.real hA.off hoff hA.side hr' hg hch hq hp fun a ha => ?_
  obtain ⟨κ, hκ⟩ := exists_pcl gl.cont gl.inj hB.simple
  have hsB := N67_1Fin.simple_map hB.simple gl.cont gl.inj
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hv' := hκ.memo hv
  have hmD := hm.meet gl.cont gl.inj hκ hB.simple hv.2.le
  have hpt : A.part t t = (B.part v v).map Ψ := by
    have h1 : (B.part v v).map Ψ = Curve.ofFun fun s => Ψ (B.run (v + (v - v) * s)) := by
      refine N62_7Fin.map_ofFun ?_ ?_
      · exact ((N17_2Window.continuous_run B).comp (by fun_prop)).continuousOn
      · exact (gl.cont.comp ((N17_2Window.continuous_run B).comp (by fun_prop))).continuousOn
    rw [h1]
    unfold Curve.part
    congr 1
    funext s
    simp only [sub_self, zero_mul, add_zero, runF hm gl.cont]
  have same : (LandsAt A t ∨ LineAt A r t y) → (LandsAt B v ∨ LineAt B r' v (M y).re) → ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ,
      A.part u t = (B.part e v).map Ψ ∧ (u = t ∧ e = v ∨ y ∉ bA.changes) ∧
        Restart C k bA gA r S A σ u x q ∧ Restart C k bB gB r' S' B σ e (M x).re p :=
    fun h1 h2 => ⟨t, ⟨ha, le_rfl⟩, v, ⟨hv.1, le_rfl⟩, y, hpt, Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  have accAB : AccAt A t → AccAt B v := fun hl b₀ hb₀ => by
    obtain ⟨-, -, e, he, -, -, -, h1, x, -, h2⟩ := accF_common gl hM hρ hA.simple hB.simple ht.2.le ⟨hv.1, hv.2.le⟩ hm hA.real hl 0 ht.1 b₀ hb₀
    exact ⟨e, he, h1, _, h2⟩
  rcases hA.arr with hl | hl | hl
  · exact same (Or.inl hl) (Or.inl (landsF gl hM hρ hA.simple hB.simple ht.2.le hvI hm hA.real hl))
  · refine same (Or.inr hl) ?_
    rcases hB.arr v hv _ hy' with hl' | hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exfalso
      -- the points of `B` close to the time `v` are real
      obtain ⟨a₁, ha₁, h1⟩ := hl
      obtain ⟨a₀, ha₀, d₀, hd₀, h2⟩ := hmD
      have hmx := max_lt ha₀.2 ha₁.2
      set c := (max a₀ a₁ + t) / 2 with hc
      have c1 : max a₀ a₁ < c := by rw [hc]; linarith
      have c2 : c < t := by rw [hc]; linarith
      have c0 : 0 ≤ c := ha₀.1.trans ((le_max_left _ _).trans c1.le)
      obtain ⟨d, hd, -, h3, -⟩ := arc_cut hsB hA.simple hd₀.1 hd₀.2 hv'.2.le ha₀.1 ha₀.2 ht.2.le h2.symm (c := c) ⟨(le_max_left _ _).trans c1.le, c2⟩
      have hd0 : 0 ≤ d := hd₀.1.trans hd.1
      obtain ⟨b₂, hb₂, h4⟩ := Param.surj hκ (t := d) ⟨hd0, hd.2.le.trans hv'.2.le⟩
      have h5 : b₂ < v := (hκ.mono.lt_iff_lt hb₂ hvI).1 (h4 ▸ hd.2)
      obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (near_seen gl hρ (B := B) (v := v) ((runF hm gl.cont).symm.trans hA.real))
      obtain ⟨e, he, h7, -⟩ := hl' (max b₂ (v - δ / 2)) (max_lt h5 (by linarith))
      have heI : e ∈ Icc (0 : ℝ) 1 := ⟨hb₂.1.trans ((le_max_left _ _).trans he.1.le), he.2.le.trans hv.2.le⟩
      obtain ⟨c', hc', h8⟩ := (landsAt_iff hB.simple heI.2).1 h7
      obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hc'.2 he.1)
      have g1 := (le_max_right _ _).trans_lt hs
      have g2 := (le_max_left b₂ (v - δ / 2)).trans_lt g1
      have g3 := (le_max_right b₂ (v - δ / 2)).trans_lt g1
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hb₂.1.trans g2.le, hs'.le.trans heI.2⟩
      have h9 := h8 s ⟨(le_max_left _ _).trans_lt hs, hs'⟩
      obtain ⟨z, hz, h10, h11⟩ := h6 s (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [he.2])
      obtain ⟨s₁, hs₁, h12⟩ : (B.map Ψ).run (κ s) ∈ A.run '' Icc c t := by
        rw [← arc_image hd0 hd.2.le hv'.2.le c0 c2.le ht.2.le h3]
        exact mem_image_of_mem _ ⟨h4 ▸ hκ.mono.monotoneOn hb₂ hsI g2.le, hκ.mono.monotoneOn hsI hvI (hs'.le.trans he.2.le)⟩
      have h13 : ∃ x : ℝ, A.run s₁ = realPt x := by
        rcases hs₁.2.eq_or_lt with h | h
        · exact ⟨y, h ▸ hA.real⟩
        · obtain ⟨x, hx, -⟩ := h1 s₁ ⟨(le_max_right _ _).trans_lt (c1.trans_le hs₁.1), h⟩
          exact ⟨x, hx⟩
      obtain ⟨x, hx⟩ := h13
      rw [hκ.run s hsI, hx] at h12
      have hxb : (x : ℂ) ∈ ball (y : ℂ) ρ := by rwa [show (x : ℂ) = z from OnePoint.coe_injective (h12.trans h10)]
      rw [gl.real hM hxb h12.symm] at h9
      exact real_not_half _ h9
  · obtain ⟨h1, a₁, ha₁, h2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, h4⟩ := m3 (accAB hl)
    obtain ⟨u, hu, e, he, he0, h5, hlu, hle, x, hx, hx'⟩ := accF_common gl hM hρ hA.simple hB.simple ht.2.le ⟨hv.1, hv.2.le⟩ hm hA.real hl (max a a₁)
      (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, h5, Or.inr h1,
      h2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, h4 e he hle _ hx'⟩

end IGBlueprint.Lib.N69_2Fin
