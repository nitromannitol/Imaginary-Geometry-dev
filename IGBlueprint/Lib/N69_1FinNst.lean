import IGBlueprint.Lib.N69_1FinGrm

/-!
# Node 69.1: the chambers near the target are lenses

`Grm.walk`: the boundary values of the chart of a chamber follow the lines in order. `Grm.nst`: the chart in the logarithmic coordinate runs along two sheets,
so the sheets are next to each other, and the image is a lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk lineArc)
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}

theorem side_real (s : Side) {x : ℝ} (hx : 0 < x) : realPt (s.sign * x) ∈ s.physicalRay := by
  refine ⟨_, ?_, rfl⟩
  cases s <;> simp [Side.ray, Side.sign, hx]

theorem side_real' (s : Side) {q : Sph} (hq : q ∈ s.physicalRay) : ∃ x > 0, q = realPt (s.sign * x) := by
  obtain ⟨y, hy, rfl⟩ := hq
  refine ⟨s.sign * y, ?_, ?_⟩
  · cases s <;> simpa [Side.ray, Side.sign] using hy
  · cases s <;> simp [Side.sign]

theorem real_cl (x : ℝ) : realPt x ∈ closure half := N7_3Fin.realPt_mem x

theorem pk_line {L : ℝ → ℂ} (x : ℝ) : pk (L x) = lineArc L (il x) := by rw [N29_5Fin.lineArc_mid (il_mem x), lt_il]

theorem Erl.bnk (E : Erl Z C T l e) (hf : Z.fits C f) {s : Side} {x : ℝ} (hx : 0 < x) :
    ∃ t ∈ Ioo (l s) (e s), f (realPt (s.sign * x)) = (Z s).run t := by
  have h : f (realPt (s.sign * x)) ∈ bank f s := ⟨_, side_real s hx, rfl⟩
  rw [hf.2 s, E.op s] at h
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht, e.symm⟩

theorem Erl.bnk' (E : Erl Z C T l e) (hf : Z.fits C f) {s : Side} {t : ℝ} (ht : t ∈ Ioo (l s) (e s)) :
    ∃ x > 0, f (realPt (s.sign * x)) = (Z s).run t := by
  have h : (Z s).run t ∈ bank f s := by rw [hf.2 s, E.op s]; exact ⟨t, ht, rfl⟩
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨x, hx, rfl⟩ := side_real' s hq
  exact ⟨x, hx, e⟩

theorem Erl.zer (E : Erl Z C T l e) (hf : Z.fits C f) (s : Side) : f (realPt (s.sign * 0)) = (Z s).run (l s) := by
  rw [mul_zero, N7_3Fin.realPt_zero, E.rl]; exact hf.1.1.2.1

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

theorem walk (E : Erl Z C T l e) (hf : Z.fits C f) (s : Side) {L : ℝ → ℂ} {n : ℤ} (hL : ProperLine L) (hs : sh a c m s = deck n ∘ L) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioi 0) ∧ StrictMonoOn τ (Ioi 0) ∧ ∀ x > 0, (∃ t ∈ Ioo (l s) (e s), τ x = κ s t ∧ f (realPt (s.sign * x)) = (Z s).run t) ∧
      Tendsto (Lc u f) (𝓝[H] ((s.sign * x : ℝ) : ℂ)) (𝓝 (sh a c m s (τ x))) := by
  have hcl : ∀ x ≥ 0, ∃ t ∈ Ico (l s) (e s), f (realPt (s.sign * x)) = (Z s).run t ∧ (0 < x → t ∈ Ioo (l s) (e s)) := fun x hx => by
    rcases eq_or_lt_of_le hx with h | h
    · exact ⟨l s, ⟨le_rfl, E.le s⟩, by rw [← h]; exact E.zer hf s, fun h' => absurd h h'.ne⟩
    · obtain ⟨t, ht, e⟩ := E.bnk hf h
      exact ⟨t, ⟨ht.1.le, ht.2⟩, e, fun _ => ht⟩
  have hdd : ∀ z, deck (-n) (deck n z) = z := fun z => by simp only [deck]; push_cast; ring
  set k : ℝ → ℂ := fun x => pk (deck (-n) (lg u (value (f (realPt (s.sign * x)))))) with hk
  have hkv : ∀ {x t : ℝ}, t ∈ Ico (l s) (e s) → f (realPt (s.sign * x)) = (Z s).run t → k x = pk (L (κ s t)) := fun {x t} ht h => by
    have h1 := G.lgr (s := s) (G.sub' (sub E ⟨ht.1, ht.2.le⟩))
    show pk (deck (-n) (lg u (value (f (realPt (s.sign * x)))))) = _
    rw [h, h1.2, hs]; exact congrArg pk (hdd _)
  have hLi : Injective L := hL.inj
  have hki : InjOn k (Ici 0) := fun x hx y hy h => by
    obtain ⟨t, ht, e1, -⟩ := hcl x hx
    obtain ⟨r, hr, e2, -⟩ := hcl y hy
    rw [hkv ht e1, hkv hr e2] at h
    have h2 := (G.km s).injOn (G.sub' (sub E ⟨ht.1, ht.2.le⟩)) (G.sub' (sub E ⟨hr.1, hr.2.le⟩)) (hLi (N29_5Fin.pk_injective h))
    rw [← h2, ← e1] at e2
    have h3 := hf.1.2 (real_cl _) (real_cl _) e2
    have h4 : s.sign * y = s.sign * x := by exact_mod_cast OnePoint.coe_injective h3
    exact (mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h4).symm
  have hkc : ContinuousOn k (Ici 0) := fun x hx => by
    obtain ⟨t, ht, e1, -⟩ := hcl x hx
    have h1 := G.lgr (s := s) (G.sub' (sub E ⟨ht.1, ht.2.le⟩))
    have h2 : ContinuousWithinAt (fun x : ℝ => f (realPt (s.sign * x))) (Ici 0) x := by
      refine ContinuousWithinAt.comp (f := fun x : ℝ => realPt (s.sign * x)) (hf.1.1.1.2 _ (real_cl _)) ?_ fun y _ => real_cl _
      exact ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).continuousWithinAt
    have h3 : f (realPt (s.sign * x)) ≠ pole := by rw [e1, (G.run s t (G.sub' (sub E ⟨ht.1, ht.2.le⟩))).2]; exact OnePoint.coe_ne_infty _
    have h4 := ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => f (realPt (s.sign * x))) (N4_5.continuousAt_value h3) h2
    have h5 : ContinuousAt (lg u) (value (f (realPt (s.sign * x)))) := by
      rw [e1]; exact (lg_diff G.hu).continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds h1.1)
    have h6 := ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => value (f (realPt (s.sign * x)))) h5 h4
    have h7 : Continuous fun z => pk (deck (-n) z) := continuous_pk.comp (by unfold deck; fun_prop)
    exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => lg u (value (f (realPt (s.sign * x))))) h7.continuousAt h6
  have hmono : ∀ {t r : ℝ}, t ∈ Icc (l s) (e s) → r ∈ Icc (l s) (e s) → t < r → il (κ s t) < il (κ s r) := fun ht hr h =>
    N29_8Geo.il_mono (G.km s (G.sub' (sub E ht)) (G.sub' (sub E hr)) h)
  obtain ⟨τ, h1, h2, h3, -⟩ := N29_7Fin.wall_clock (q := L) hL (il_mem (κ s (l s))).1.le (il_mem (κ s (e s))).2.le hkc hki
    (by rw [hkv ⟨le_rfl, E.le s⟩ (E.zer hf s), pk_line]) fun x hx => by
      obtain ⟨t, ht, e1, h⟩ := hcl x (le_of_lt hx)
      have ht' := h hx
      refine ⟨il (κ s t), ⟨hmono ⟨le_rfl, (E.le s).le⟩ (Ioo_subset_Icc_self ht') ht'.1, hmono (Ioo_subset_Icc_self ht') ⟨(E.le s).le, le_rfl⟩ ht'.2⟩, ?_⟩
      rw [hkv ht e1, pk_line]
  refine ⟨τ, h1, h2, fun x hx => ?_⟩
  obtain ⟨t, ht, e1, h⟩ := hcl x (le_of_lt hx)
  have h4 : τ x = κ s t := hLi (N29_5Fin.pk_injective ((h3 x hx).symm.trans (hkv ht e1)))
  refine ⟨⟨t, h hx, h4, e1⟩, ?_⟩
  rw [h4]
  refine G.limB E hf self_mem_nhdsWithin (real_cl _) ?_ ⟨ht.1, ht.2.le⟩ e1
  exact (OnePoint.continuous_coe.tendsto _).comp (tendsto_id.mono_left nhdsWithin_le_nhds)

omit G in
/-- A free time in the walk. -/
theorem walk_free {τ : ℝ → ℝ} (h1 : ContinuousOn τ (Ioi 0)) {P : ℝ → Prop}
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, P x) (h2 : StrictMonoOn τ (Ioi 0)) : ∃ x > 0, P (τ x) := by
  have h3 : τ 1 < τ 2 := h2 (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) (by norm_num)
  obtain ⟨y, hy, hp⟩ := hP _ _ h3
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) (h1.mono fun x hx => lt_of_lt_of_le one_pos hx.1) (Ioo_subset_Icc_self hy)
  exact ⟨x, lt_of_lt_of_le one_pos hx.1, hp⟩

/-- **The chart runs along two sheets.** -/
theorem nst (E : Erl Z C T l e) (hf : Z.fits C f) : ∃ p q : ℝ → ℝ, Nst a c m (Lc u f) p q ∧
    (∀ x > 0, ∃ t ∈ Ioo (l .right) (e .right), p x = κ .right t ∧ f (realPt x) = (Z .right).run t) ∧
      ∀ x < 0, ∃ t ∈ Ioo (l .left) (e .left), q x = κ .left t ∧ f (realPt x) = (Z .left).run t := by
  obtain ⟨p, p1, p2, p3⟩ := G.walk E hf .right (L := a.pos) (n := 0) G.pr.la (N29_5Fin.deck_zero_comp _).symm
  obtain ⟨q, q1, q2, q3⟩ := G.walk E hf .left (L := c.pos) (n := m) G.pr.lc rfl
  have sr : ∀ x : ℝ, Side.right.sign * x = x := fun x => by simp [Side.sign]
  have sl : ∀ x : ℝ, Side.left.sign * x = -x := fun x => by simp [Side.sign]
  obtain ⟨x, hx, hxf⟩ := walk_free p1 G.fra p2
  obtain ⟨y, hy, hyf⟩ := walk_free q1 G.frc q2
  refine ⟨p, fun x => q (-x), ⟨G.diffL E.disk hf, G.injL E.disk hf, G.off E hf .right, fun j => ?_, G.rim E hf, fun x hx => ?_, fun x hx => ?_, p2, p1,
    ⟨x, hx, hxf⟩, ⟨-y, by linarith, by rw [neg_neg]; exact hyf⟩⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h := G.off E hf .left (j - m)
    have e1 : deck (j - m) ∘ sh a c m .left = deck j ∘ c.pos := by
      show deck (j - m) ∘ (deck m ∘ c.pos) = _
      rw [deck_deck, sub_add_cancel]
    rwa [e1] at h
  · have h := (p3 x hx).2
    rwa [sr] at h
  · have h := (q3 (-x) (by linarith)).2
    rw [sl, neg_neg] at h; exact h
  · have h := (p3 x hx).1
    rwa [sr] at h
  · have h := (q3 (-x) (by linarith)).1
    rwa [sl, neg_neg] at h

/-- **The sheets are next to each other.** -/
theorem m0 (E : Erl Z C T l e) (hf : Z.fits C f) : m = 0 := by
  obtain ⟨p, q, N, -⟩ := G.nst E hf
  exact N.zero G.pr

/-- **A chamber near the target is a lens.** -/
theorem lens (E : Erl Z C T l e) (hf : Z.fits C f) : ∃ j : Lens, j.incident a c ∧ points j.dom = Lc u f '' H := by
  obtain ⟨p, q, N, -⟩ := G.nst E hf
  exact N.lens G.pr

end Grm

end IGBlueprint.Lib.N69_1Fin
