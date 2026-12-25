import IGBlueprint.Lib.N29_13FinLapSmp
import IGBlueprint.Lib.N29_13FinFam
import IGBlueprint.Lib.N37_1FinSheet

/-!
# Node 29.13: the rule between the sheets of one conic field

`Lap`: the rule 27.5 with exact heights at the fresh contacts of two rays of a family where the logarithms of the two
labels differ by a number of turns; the second ray is read with the angle of its sheet. `ae_lap`: families with this rule
exist for almost every conic field and all finite sets of labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N37_1Fin (up ok_up log_up field_up angUp)

variable {p : Seed} {S : ℝ → PlaneField → Ray}

/-- The rule between the sheets. -/
def Lap (p : Seed) (φ : ℝ) (s : Finset Lab) (δ : Lab → ℕ → Ray) : Prop :=
  ∀ i : ℤ, ∀ L ∈ s, ∀ L' ∈ s, ∀ n n', rs n ∈ points (wd L) → rs n' ∈ points (wd L') → ∀ a b,
    (cp p.q φ L n (δ L n)).freshAt (cp p.q (angUp p φ (-i)) L' n' (δ L' n')) a b →
    (cp p.q φ L n (δ L n)).pos a ∈ points L.win → (cp p.q φ L n (δ L n)).pos a ∈ points L'.win →
    L'.sh.log ((cp p.q φ L n (δ L n)).pos a) = L.sh.log ((cp p.q φ L n (δ L n)).pos a) + N31_6Fin.turn i →
      ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (cp p.q φ L n (δ L n))
        (cp p.q (angUp p φ (-i)) L' n' (δ L' n')) a b

theorem angUp_shift (hp : p.good) (hk : flowing p.q) (φ : ℝ) (i : ℤ) :
    angUp p φ (-i) * (Seed.flow p.q 0 0).σ + p.A * (fullTurn * i) = φ * (Seed.flow p.q 0 0).σ := by
  have hσ : p.σ ≠ 0 := (σ_pos hp hk.2).ne'
  show angUp p φ (-i) * p.σ + _ = φ * p.σ
  unfold angUp
  field_simp
  push_cast; ring

theorem over_lap (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q) {φ : ℝ} {W : Type}
    [MeasurableSpace W] {J : Measure W} {X : W → PlaneField} {L L' : Lab} (hL : L.ok ⊤) (hL' : L'.ok ⊤)
    {Y : W → Std (wd L)} {Y' : W → Std (wd L')} (h : Over p S φ J X L Y) (h' : Over p S φ J X L' Y') :
    ∀ᵐ e ∂J, ∀ (l : ℤ) (i i' : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N N' : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → ballWin (ratC q) ρ ≤ L'.win → zs L i ∉ Metric.ball (ratC q) ρ →
      zs L' i' ∉ Metric.ball (ratC q) ρ →
      restrictField (ballWin (ratC q) ρ) (Y e).1 =
        shift (restrictField (ballWin (ratC q) ρ) (Y' e).1) (p.A * (fullTurn * l)) → ∀ s t,
      (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).freshAt
        (Passage.fromRay (wd L') (zs L' i') (raysOf (Y' e) i') (.flow p.q 0 0) (angUp p φ (-l)) 0) s t →
      (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).pos s ∈
        points (ballWin (ratC q) ρ) →
      (discSheet (zs L i) (ratC q) N).marked (wd L) (raysOf (Y e) i) s 0 →
      (discSheet (zs L' i') (ratC q) N').marked (wd L') (raysOf (Y' e) i') t 0 →
        ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T
          (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0)
          (Passage.fromRay (wd L') (zs L' i') (raysOf (Y' e) i') (.flow p.q 0 0) (angUp p φ (-l)) 0) s t := by
  obtain ⟨Λ, C, -⟩ := h
  obtain ⟨Λ', C', -⟩ := h'
  have := C.prob
  obtain ⟨g1, g2, -⟩ := disc_facts (q := ratC L'.q) (rad_pos hL')
  simp only [ae_all_iff]
  intro l i i' q ρ N N' h1 h2 h2' h3 h3'
  have h4 := helpers_shift h27 C.mY C'.mY C.lY C'.lY (angUp_shift hp hk φ l) C.fam C'.fam g1 g2
    (h2.trans (win_le hL)) (h2'.trans (win_le hL')) (j₀ := discSheet (zs L i) (ratC q) N)
    (j₁ := discSheet (zs L' i') (ratC q) N') (i₀ := i) (i₁ := i') rfl rfl (discSheet_over h1 h3 N)
    (discSheet_over h1 h3' N')
  filter_upwards [h4] with e he hf s t c1 c2 c3 c4
  exact ⟨_, _, he hf s t c1 c2 c3 c4⟩

/-- **The rays of finitely many discs, with the rule between the sheets.** -/
theorem ae_lap (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {Φ : WPField p.r → PlaneRay} (hS : ∀ α, Smp p Φ α (S α)) (φ : ℝ) :
    ∀ᵐ H ∂plaw p, ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ ∧ Lap p φ s δ := by
  refine ae_all_iff.2 fun s => ?_
  by_cases hs : ∀ L ∈ s, L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hs
  obtain ⟨W, mW, J, X, Y, h1, h2, h3, h4, h5⟩ := exists_chain hp hk.2 hS φ s hs
  have a0 : ∀ᵐ e ∂J, ∀ L : s, restrictField L.1.win (Y L.1 e).1 = L.1.sh.field L.1.win p (X e) :=
    ae_all_iff.2 fun L => by
      obtain ⟨Λ, C, -⟩ := h5 L.1 L.2
      exact C.field
  have a1 : ∀ᵐ e ∂J, ∀ L : s, ∀ i, Pd hk hG φ (zs L.1 i) ((Y L.1 e).1 : Fld (wd L.1)) (raysOf (Y L.1 e) i) :=
    ae_all_iff.2 fun L => over_pd hk hG (hs L.1 L.2) (h5 L.1 L.2)
  have a2 := ae_all_iff.2 fun L : s => ae_all_iff.2 fun L' : s =>
    over_lap h27 hp hk (hs L.1 L.2) (hs L'.1 L'.2) (h5 L.1 L.2) (h5 L'.1 L'.2)
  filter_upwards [h4 _ (a0.and (a1.and a2))] with H ⟨e, hX, b0, b1, b2⟩ _
  subst hX
  have key : Lap p φ s fun L => raysOf (Y L e) := fun l L hL L' hL' n n' hn hn' a b c1 c2 c3 c4 => by
    have d1 := b1 ⟨L, hL⟩ n
    have d1' := b1 ⟨L', hL'⟩ n'
    have d3 := b2 ⟨L, hL⟩ ⟨L', hL'⟩ l n n'
    dsimp only at d1 d1' d3
    rw [zs_eq hn] at d1 d3
    rw [zs_eq hn'] at d1' d3
    set x := (cp p.q φ L n (raysOf (Y L e) n)).pos a with hx
    have hx' : (cp p.q φ L' n' (raysOf (Y L' e) n')).pos b = x := c1.2.2.symm
    have ha : a ∈ N25_6Fin.Alive (around (wd L) (rs n)) (raysOf (Y L e) n) := c1.1.2.1.1
    have hb : b ∈ N25_6Fin.Alive (around (wd L') (rs n')) (raysOf (Y L' e) n') := c1.2.1.2.1.1
    have n1 : x ≠ rs n := d1.fine.ray_ne ha p.q φ
    have n2 : x ≠ rs n' := by rw [← hx']; exact d1'.fine.ray_ne hb p.q φ
    obtain ⟨q, ρ, r1, r2, r3, r4⟩ := exists_ratball
      ((L.win.isOpen.inter L'.win.isOpen).inter isOpen_compl_singleton)
      (⟨⟨c2, c3⟩, n2⟩ : x ∈ (points L.win ∩ points L'.win) ∩ {rs n'}ᶜ) n1
    have hB : ballWin (ratC q) ρ ≤ L.win := by
      show points (ballWin (ratC q) ρ) ⊆ _
      rw [points_ball]; exact fun w hw => (r2 hw).1.1
    have hB' : ballWin (ratC q) ρ ≤ L'.win := by
      show points (ballWin (ratC q) ρ) ⊆ _
      rw [points_ball]; exact fun w hw => (r2 hw).1.2
    have hxB : x ∈ points (ballWin (ratC q) ρ) := by rw [points_ball]; exact r4
    have o := (hs L hL).over
    have o' := (hs L' hL').over
    have ou : (up L l).sh.over L.win := (ok_up (hs L hL) l).over
    have hlog : EqOn L'.sh.log (up L l).sh.log (points (ballWin (ratC q) ρ)) :=
      sheet_eqOn (l := L'.sh) (l' := (up L l).sh) rfl (over_mono hB' o') (over_mono hB ou)
        (by rw [points_ball]; exact (convex_ball _ _).isPreconnected) hxB (by rw [log_up]; exact c4)
    have e1 : restrictField (ballWin (ratC q) ρ) (Y L e).1 = L.sh.field (ballWin (ratC q) ρ) p (X e) := by
      rw [← restrict_restrict hB (win_le (hs L hL)), b0 ⟨L, hL⟩]
      exact restrict_field hB le_top o p (X e)
    have e2 : restrictField (ballWin (ratC q) ρ) (Y L' e).1 = L'.sh.field (ballWin (ratC q) ρ) p (X e) := by
      rw [← restrict_restrict hB' (win_le (hs L' hL')), b0 ⟨L', hL'⟩]
      exact restrict_field hB' le_top o' p (X e)
    have e3 : (up L l).sh.field (ballWin (ratC q) ρ) p (X e) =
        shift (L.sh.field (ballWin (ratC q) ρ) p (X e)) (-p.A * (fullTurn * l)) := by
      have h6 := congrArg (restrictField (ballWin (ratC q) ρ)) (field_up (hs L hL) p (X e) l)
      rw [N29_12Fin.restrict_shift hB, restrict_field hB le_top o p (X e)] at h6
      exact (restrict_field hB le_top ou p (X e)).symm.trans h6
    have hf : restrictField (ballWin (ratC q) ρ) (Y L e).1 =
        shift (restrictField (ballWin (ratC q) ρ) (Y L' e).1) (p.A * (fullTurn * l)) := by
      rw [e1, e2, field_eq hlog p (X e), e3, N25_2Pin.shift_shift,
        show -p.A * (fullTurn * l) + p.A * (fullTurn * l) = 0 by ring, N25_2Pin.shift_zero]
    have r5 : rs n' ∉ Metric.ball (ratC q) ρ := fun h => (r2 h).2 rfl
    obtain ⟨N, hN⟩ := exists_marked r1 r3 d1.fine ha (by
      rw [d1.fine.ray_atPoint ha p.q φ]; exact hxB) 0
    obtain ⟨N', hN'⟩ := exists_marked r1 r5 d1'.fine hb (by
      rw [d1'.fine.ray_atPoint hb p.q φ]; exact hx' ▸ hxB) 0
    exact d3 q ρ N N' r1 hB hB' r3 r5 hf a b c1 hxB hN hN'
  refine ⟨fun L => (Y L e).1, fun L => raysOf (Y L e), ⟨fun L hL => b0 ⟨L, hL⟩, fun L hL n hn => ?_,
    fun L hL L' hL' n n' hn hn' a b c1 c2 c3 c4 => ?_⟩, key⟩
  · have := b1 ⟨L, hL⟩ n
    rwa [zs_eq hn] at this
  · have h0 : angUp p φ (-0) = φ := by simp [angUp]
    have h6 := key 0 L hL L' hL' n n' hn hn' a b
    rw [h0] at h6
    exact h6 c1 c2 c3 (by rw [← c4]; simp [N31_6Fin.turn])

end IGBlueprint.Lib.N29_13Fin
