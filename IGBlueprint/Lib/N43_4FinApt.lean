import IGBlueprint.Lib.N43_4FinLop
import IGBlueprint.Lib.N43_4FinHlp
import IGBlueprint.Lib.N43_4FinOpp
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 43.4: two arms without relays (deterministic)

`apart`: arms of different colours are disjoint. `joins_of_free`: if the arms of the other colour from a dense list miss two arms of
one colour, then these go on together after every common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

local notation "𝕀" => unitInterval

variable {s : Side} {a b c : Curve} {d : ℕ → ℂ} {R R' : ℕ → Curve}

/-- An arm does not contain the end of an arm of the other colour. -/
theorem end_apart (fR : ∀ i, (R i).Simple) (fR' : ∀ i, (R' i).Simple) (ha : Arm s a) (haH : Helped a d R) (hc : Arm s.opp c)
    (hcH : Helped c d R') (hp : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R' i).trace)
    (ho : ∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (R i).trace → m ∉ (R' j).trace)
    (hP : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).finish = realPt x → (R' j).finish = realPt x →
      ((R i).trace ∩ (R' j).trace ∩ half).Nonempty)
    (hM : ∀ j, pt (d j) ≠ a.start → ∀ x ∈ s.opp.ray, (R' j).finish = realPt x → ∀ t ∈ 𝕀, a.run t = realPt x → ¬ Lands a t →
      ((R' j).trace ∩ a.trace ∩ half).Nonempty) {t : ℝ} (ht : t ∈ 𝕀) (h : a.run t = c.run 1) : False := by
  obtain ⟨x, hx, hxc⟩ := hc.finish
  change realPt x = c.run 1 at hxc
  have h1 : t < 1 := ha.lt_one ht fun h2 => shore_disj h2 (by rw [h]; exact hc.finish)
  have hxa : a.run t = realPt x := h.trans hxc.symm
  obtain ⟨j, hj, t₂, ht₂, -, q', hq', g2⟩ := help_land hcH hc.simple fR' le_rfl (hxc ▸ real_not_half x) (lands_end hc) a.start
  have e2 : (R' j).run 1 = realPt x :=
    (g2.finish hc.simple (fR' j) ht₂.1.le ht₂.2.le le_rfl hq'.1 hq'.2.le le_rfl).symm.trans hxc.symm
  by_cases hl : Lands a t
  · obtain ⟨i, hi, t₁, ht₁, -, q, hq, g3⟩ := help_land haH ha.simple fR h1.le (hxa ▸ real_not_half x) hl (pt (d j))
    have e1 : (R i).run 1 = realPt x :=
      (g3.finish ha.simple (fR i) ht₁.1.le ht₁.2.le h1.le hq.1 hq.2.le le_rfl).symm.trans hxa
    have hij : d i ≠ d j := fun e => hi (by rw [e])
    obtain ⟨m, ⟨h3, h4⟩, hm⟩ := hP i j hij x hx e1 e2
    exact ho i j hij m hm h3 h4
  · obtain ⟨m, ⟨h3, τ, hτ, rfl⟩, hm⟩ := hM j hj x hx e2 t ht hxa hl
    have h0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e => hp j hj (by rw [← e] at h3; exact h3)
    have h1 : τ < 1 := ha.lt_one hτ fun h => shore_not_half h hm
    obtain ⟨i, hi, _, _, _, _, _, _, q, hq, g⟩ := help_in haH ha.simple fR ⟨h0, h1⟩ hm (pt (d j))
    exact ho i j (fun e => hi (by rw [e])) _ hm ⟨q, ⟨hq.1, hq.2.le⟩, g.1.symm⟩ h3

/-- **Arms of different colours** have no common point but a common start. -/
theorem meet_zero (fR : ∀ i, (R i).Simple) (fR' : ∀ i, (R' i).Simple) (ha : Arm s a) (haH : Helped a d R) (hc : Arm s.opp c)
    (hcH : Helped c d R') (hp : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R' i).trace)
    (hp' : ∀ i, pt (d i) ≠ c.start → c.start ∉ (R i).trace)
    (ho : ∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (R i).trace → m ∉ (R' j).trace)
    (hP : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).finish = realPt x → (R' j).finish = realPt x →
      ((R i).trace ∩ (R' j).trace ∩ half).Nonempty)
    (hP' : ∀ i j, d i ≠ d j → ∀ x ∈ s.ray, (R' i).finish = realPt x → (R j).finish = realPt x →
      ((R' i).trace ∩ (R j).trace ∩ half).Nonempty)
    (hM : ∀ j, pt (d j) ≠ a.start → ∀ x ∈ s.opp.ray, (R' j).finish = realPt x → ∀ t ∈ 𝕀, a.run t = realPt x → ¬ Lands a t →
      ((R' j).trace ∩ a.trace ∩ half).Nonempty)
    (hM' : ∀ j, pt (d j) ≠ c.start → ∀ x ∈ s.ray, (R j).finish = realPt x → ∀ t ∈ 𝕀, c.run t = realPt x → ¬ Lands c t →
      ((R j).trace ∩ c.trace ∩ half).Nonempty) {t t' : ℝ} (ht : t ∈ 𝕀) (ht' : t' ∈ 𝕀) (h : c.run t' = a.run t) : t = 0 ∧ t' = 0 := by
  by_cases hh : a.run t ∈ half
  · have hh' : c.run t' ∈ half := h ▸ hh
    have h1 : t < 1 := ha.lt_one ht fun h => shore_not_half h hh
    have h1' : t' < 1 := hc.lt_one ht' fun h => shore_not_half h hh'
    rcases eq_or_lt_of_le ht.1 with e | h0 <;> rcases eq_or_lt_of_le ht'.1 with e' | h0'
    · exact ⟨e.symm, e'.symm⟩
    · exfalso
      obtain ⟨i, hi, _, _, _, _, _, _, q, hq, h2⟩ := help_in hcH hc.simple fR' ⟨h0', h1'⟩ hh' a.start
      exact hp i hi ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans (h.trans (by rw [← e]; rfl))⟩
    · exfalso
      obtain ⟨i, hi, _, _, _, _, _, _, q, hq, h2⟩ := help_in haH ha.simple fR ⟨h0, h1⟩ hh c.start
      exact hp' i hi ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans (h.symm.trans (by rw [← e']; rfl))⟩
    · exfalso
      obtain ⟨i, -, _, _, _, _, _, _, q, hq, h2⟩ := help_in haH ha.simple fR ⟨h0, h1⟩ hh pole
      obtain ⟨j, hj, _, _, _, _, _, _, q', hq', h2'⟩ := help_in hcH hc.simple fR' ⟨h0', h1'⟩ hh' (pt (d i))
      exact ho i j (fun e => hj (by rw [e])) _ hh ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm⟩ ⟨q', ⟨hq'.1, hq'.2.le⟩, h2'.1.symm.trans h⟩
  · exfalso
    have hh' : c.run t' ∉ half := h ▸ hh
    rcases hc.mem ht' hh' with ⟨rfl, -⟩ | ⟨-, h2⟩
    · exact end_apart fR fR' ha haH hc hcH hp ho hP hM ht h.symm
    · rw [opp_opp, h] at h2
      rcases ha.mem ht hh with ⟨rfl, -⟩ | ⟨-, h3⟩
      · refine end_apart (s := s.opp) fR' fR hc hcH (by rw [opp_opp]; exact ha) haH hp' (fun i j hij m hm h4 h5 =>
          ho j i hij.symm m hm h5 h4) (by rw [opp_opp]; exact hP') (by rw [opp_opp]; exact hM') ht' h
      · exact shore_disj h2 h3

/-- **Arms of different colours are disjoint**, if they have different starts. -/
theorem apart (fR : ∀ i, (R i).Simple) (fR' : ∀ i, (R' i).Simple) (ha : Arm s a) (haH : Helped a d R) (hc : Arm s.opp c)
    (hcH : Helped c d R') (hp : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R' i).trace)
    (hp' : ∀ i, pt (d i) ≠ c.start → c.start ∉ (R i).trace)
    (ho : ∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (R i).trace → m ∉ (R' j).trace)
    (hP : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).finish = realPt x → (R' j).finish = realPt x →
      ((R i).trace ∩ (R' j).trace ∩ half).Nonempty)
    (hP' : ∀ i j, d i ≠ d j → ∀ x ∈ s.ray, (R' i).finish = realPt x → (R j).finish = realPt x →
      ((R' i).trace ∩ (R j).trace ∩ half).Nonempty)
    (hM : ∀ j, pt (d j) ≠ a.start → ∀ x ∈ s.opp.ray, (R' j).finish = realPt x → ∀ t ∈ 𝕀, a.run t = realPt x → ¬ Lands a t →
      ((R' j).trace ∩ a.trace ∩ half).Nonempty)
    (hM' : ∀ j, pt (d j) ≠ c.start → ∀ x ∈ s.ray, (R j).finish = realPt x → ∀ t ∈ 𝕀, c.run t = realPt x → ¬ Lands c t →
      ((R j).trace ∩ c.trace ∩ half).Nonempty) (hs : a.start ≠ c.start) : Disjoint a.trace c.trace := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  obtain ⟨rfl, rfl⟩ := meet_zero fR fR' ha haH hc hcH hp hp' ho hP hP' hM hM' ht ht' h
  exact hs h.symm

/-! ### Arms in the plane -/

theorem Arm.no_pole (ha : Arm s a) : pole ∉ a.trace := by
  rintro ⟨t, ht, e⟩
  have h1 : pole ∉ half := by rintro ⟨u, -, h⟩; exact OnePoint.coe_ne_infty u h
  have h2 : ∀ c : Side, pole ∉ c.physicalRay := by rintro c ⟨u, -, h⟩; exact OnePoint.coe_ne_infty _ h
  rcases ha.mem ht (e ▸ h1) with h | h
  · exact h2 _ (e ▸ h.2)
  · exact h2 _ (e ▸ h.2)

/-- The arm as a path in the plane. -/
def pl (a : Curve) (t : ℝ) : ℂ := value (a.run t)

theorem Arm.pt_pl (ha : Arm s a) {t : ℝ} (ht : t ∈ 𝕀) : pt (pl a t) = a.run t := by
  have h : a.run t ≠ pole := fun e => ha.no_pole ⟨t, ht, e⟩
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
  show pt (value (a.run t)) = _
  rw [← hz]; rfl

theorem Arm.pl_cont (ha : Arm s a) : ContinuousOn (pl a) 𝕀 :=
  (N10_8Fin.Wc.value_cont ha.no_pole).comp (cont a).continuousOn fun t ht => ⟨t, ht, rfl⟩

theorem Arm.pl_inj (ha : Arm s a) : InjOn (pl a) 𝕀 := fun t ht u hu e =>
  ha.simple ht hu (by rw [← ha.pt_pl ht, ← ha.pt_pl hu, e])

theorem mem_half_pt {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨by rintro ⟨u, hu, e⟩; rw [← OnePoint.coe_injective e]; exact hu, fun h => ⟨z, h, rfl⟩⟩

theorem mem_ray_pt {c : Side} {z : ℂ} (h : pt z ∈ c.physicalRay) : z = (z.re : ℂ) ∧ z.im = 0 ∧ 0 < c.sign * z.re := by
  obtain ⟨x, hx, e⟩ := h
  have e' : (x : ℂ) = z := OnePoint.coe_injective e
  rw [← e']; exact ⟨by simp, by simp, by rw [Complex.ofReal_re]; exact hx⟩

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem Arm.two (ha : Arm s a) : Two s.sign (pl a) := by
  have hcase : ∀ t ∈ 𝕀, 0 < (pl a t).im ∨ t = 1 ∧ (pl a t).im = 0 ∧ 0 < s.sign * (pl a t).re ∨
      t < 1 ∧ (pl a t).im = 0 ∧ s.sign * (pl a t).re < 0 := fun t ht => by
    by_cases h : a.run t ∈ half
    · rw [← ha.pt_pl ht] at h; exact .inl (mem_half_pt.1 h)
    · rcases ha.mem ht h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← ha.pt_pl ht] at h2; exact .inr (.inl ⟨h1, (mem_ray_pt h2).2⟩)
      · rw [← ha.pt_pl ht] at h2
        obtain ⟨-, h3, h4⟩ := mem_ray_pt h2
        rw [sign_opp] at h4
        exact .inr (.inr ⟨h1, h3, by linarith⟩)
  refine ⟨ha.pl_cont, ha.pl_inj, fun t ht => ?_, ?_, fun t ht h => ?_⟩
  · rcases hcase t ht with h | h | h
    · exact h.le
    · exact h.2.1.ge
    · exact h.2.1.ge
  · have h1 := ha.finish
    rw [show a.finish = pt (pl a 1) from (ha.pt_pl ⟨zero_le_one, le_rfl⟩).symm] at h1
    exact (mem_ray_pt h1).2
  · rcases hcase t (Ico_subset_Icc_self ht) with h1 | h1 | h1
    · exact absurd h h1.ne'
    · exact absurd h1.1 ht.2.ne
    · exact h1.2.2

/-- **Two arms of one colour go on together** after a common point, if the arms of the other colour from the seeds miss them. -/
theorem joins_of_free (ha : Arm s a) (hb : Arm s b) (hd : denseList hWin d) {C : ℕ → Curve} (hC : ∀ i, Arm s.opp (C i) ∧ (C i).start = pt (d i))
    (h1 : ∀ i, pt (d i) ≠ a.start → Disjoint a.trace (C i).trace) (h2 : ∀ i, pt (d i) ≠ b.start → Disjoint b.trace (C i).trace) {t u : ℝ}
    (ht : t ∈ 𝕀) (hu : u ∈ 𝕀) (h : a.run t = b.run u) : Joins a t b u := by
  have hF : Free s.sign (pl a) (pl b) := by
    intro O hO hne
    have hO' : IsOpen (O ∩ H ∩ {pl a 0, pl b 0}ᶜ) := (hO.inter QuantumZipper.isOpen_H).inter (Set.toFinite _).isClosed.isOpen_compl
    have hne' : (O ∩ H ∩ {pl a 0, pl b 0}ᶜ).Nonempty := by
      by_contra hcon
      have h3 : O ∩ H ⊆ {pl a 0, pl b 0} := fun z hz => by
        by_contra hz'; exact hcon ⟨z, hz, hz'⟩
      obtain ⟨z, hz⟩ := hne
      have h4 := infinite_of_mem_nhds z ((hO.inter QuantumZipper.isOpen_H).mem_nhds hz)
      exact h4 ((Set.toFinite _).subset h3)
    obtain ⟨z, hz⟩ := hne'
    obtain ⟨y, hy, i, rfl⟩ := mem_closure_iff.1 (hd.2 (show z ∈ points hWin from hz.1.2)) _ hO' hz
    obtain ⟨hCi, hCs⟩ := hC i
    have e0 : pl (C i) 0 = d i := by
      show value ((C i).start) = _
      rw [hCs]; rfl
    have hn1 : pt (d i) ≠ a.start := fun e => hy.2 (.inl (by show d i = value a.start; rw [← e]; rfl))
    have hn2 : pt (d i) ≠ b.start := fun e => hy.2 (.inr (by show d i = value b.start; rw [← e]; rfl))
    have hdis : ∀ {f : Curve}, Arm s f → Disjoint f.trace (C i).trace → Disjoint (pl (C i) '' 𝕀) (pl f '' 𝕀) := fun hf hh => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      refine disjoint_left.1 hh ⟨q, hq, rfl⟩ ⟨p, hp, ?_⟩
      rw [← hCi.pt_pl hp, ← hf.pt_pl hq, e]
    have hT := hCi.two
    refine ⟨pl (C i) '' 𝕀, isPreconnected_Icc.image _ hT.cont, ⟨d i, ⟨0, ⟨le_rfl, zero_le_one⟩, e0⟩, hy.1.1⟩, ?_,
      ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hT.last.1, ?_⟩, hdis ha (h1 i hn1), hdis hb (h2 i hn2)⟩
    · rintro _ ⟨p, hp, rfl⟩; exact hT.up p hp
    · have := hT.last.2; rw [sign_opp] at this; linarith
  have hF' : Free s.sign (pl b) (pl a) := fun O h3 h4 => by
    obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := hF O h3 h4; exact ⟨C, c1, c2, c3, c4, c6, c5⟩
  have e : pl a t = pl b u := congrArg value h
  have key : ∀ {f g : Curve}, Arm s f → Arm s g → ∀ {t u : ℝ}, t ∈ 𝕀 → u ∈ 𝕀 → pl f '' Icc t 1 ⊆ pl g '' Icc u 1 →
      f.run '' Icc t 1 ⊆ g.run '' Icc u 1 := by
    intro f g hf hg t u ht hu hh
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', e'⟩ := hh ⟨r, hr, rfl⟩
    exact ⟨r', hr', by rw [← hf.pt_pl ⟨ht.1.trans hr.1, hr.2⟩, ← hg.pt_pl ⟨hu.1.trans hr'.1, hr'.2⟩, e']⟩
  exact ⟨h, Subset.antisymm (key ha hb ht hu (follow ha.two hb.two hF ht hu e)) (key hb ha hu ht (follow hb.two ha.two hF' hu ht e.symm))⟩

end IGBlueprint.Lib.N43_4Fin
