import IGBlueprint.Lib.N9_4FinQ
import IGBlueprint.Lib.N9_4FinTlt2
import IGBlueprint.Lib.N9_3Fin

/-!
# Node 9.4: changing ends of a profile and letting the changes escape

`fam3`: the densities of the changed profiles form a family as in `Fam3`. `change_lim`: if the changed
profiles have finite signed laws which are stationary, then the profile has a finite signed law, and the
signed laws of the changed profiles converge to it setwise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

variable {k : ℝ} {p : Profile} {a b : ℕ → Side → ℝ}

/-- The weight of the changed ends. -/
def wW (k : ℝ) (p : Profile) (fb ft : Side → Bool) (a b : Side → ℝ) (c : Curve) : ℝ :=
  eW k (fb .left) (ft .left) (a .left) (b .left) .left (p.wall .left) c *
    eW k (fb .right) (ft .right) (a .right) (b .right) .right (p.wall .right) c

/-- The correction of the density. -/
def wB (k : ℝ) (p : Profile) (fb ft : Side → Bool) (a b : Side → ℝ) (c : Curve) : ℝ :=
  eB k (fb .left) (ft .left) (a .left) (b .left) .left (p.wall .left) c *
    eB k (fb .right) (ft .right) (a .right) (b .right) .right (p.wall .right) c

/-- The marks at which the side derivatives are controlled. -/
def allM (p : Profile) (a b : Side → ℝ) : List ℝ :=
  (mks p .left ++ mks p .right) ++ [Side.left.sign * a .left, Side.left.sign * b .left,
    Side.right.sign * a .right, Side.right.sign * b .right]

theorem allM_len (p : Profile) (a b : Side → ℝ) :
    (allM p a b).length = (p.wall .left).steps.length + (p.wall .right).steps.length + 4 := by
  simp [allM, mks, add_assoc]

theorem mem_mks {s : Side} {x : ℝ} (hx : x ∈ mks p s) (a b : Side → ℝ) : x ∈ allM p a b := by
  cases s <;> simp [allM, hx]

theorem mem_a (p : Profile) (a b : Side → ℝ) (s : Side) : s.sign * a s ∈ allM p a b := by
  cases s <;> simp [allM]

theorem mem_b (p : Profile) (a b : Side → ℝ) (s : Side) : s.sign * b s ∈ allM p a b := by
  cases s <;> simp [allM]

/-- Every controlled mark is a mark of the profile with all ends changed. -/
theorem allM_mark (p : Profile) (a b : Side → ℝ) {x : ℝ} (hx : x ∈ allM p a b) :
    ∃ s, ∃ m ∈ ((pmend p (fun _ => true) (fun _ => true) a b).wall s).steps, x = s.sign * m.1 := by
  have e : ∀ s, ((pmend p (fun _ => true) (fun _ => true) a b).wall s).steps =
      (a s, 2 * (p.wall s).bottom) :: (p.wall s).steps ++ [(b s, -2 * ((p.wall s).changeBottom (a s)).top)] :=
    fun s => by simp [pmend, mend, Wall.changeTop, Wall.changeBottom]
  have h1 : ∀ s, x ∈ mks p s → ∃ s, ∃ m ∈ ((pmend p (fun _ => true) (fun _ => true) a b).wall s).steps,
      x = s.sign * m.1 := fun s h => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
    exact ⟨s, m, by rw [e]; simp [hm], rfl⟩
  have ha : ∀ s, x = s.sign * a s → ∃ s, ∃ m ∈ ((pmend p (fun _ => true) (fun _ => true) a b).wall s).steps,
      x = s.sign * m.1 := fun s h => ⟨s, (a s, 2 * (p.wall s).bottom), by rw [e]; simp, h⟩
  have hb : ∀ s, x = s.sign * b s → ∃ s, ∃ m ∈ ((pmend p (fun _ => true) (fun _ => true) a b).wall s).steps,
      x = s.sign * m.1 := fun s h => ⟨s, (b s, -2 * ((p.wall s).changeBottom (a s)).top), by rw [e]; simp, h⟩
  simp only [allM, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | h | h | h | h
  exacts [h1 _ h, h1 _ h, ha _ h, hb _ h, ha _ h, hb _ h]

theorem allM_aem (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) {a b : Side → ℝ}
    (h : ∀ s, (p.wall s).endCuts (a s) (b s)) {x : ℝ} (hx : x ∈ allM p a b) :
    AEMeasurable (fun c => sideD c x) (p.reference k) ∧ x ≠ 0 := by
  obtain ⟨s, m, hm, rfl⟩ := allM_mark p a b hx
  have hv := pmend_valid (fb := fun _ => true) (ft := fun _ => true) hp h
  refine ⟨?_, ?_⟩
  · rw [← ref_pmend (fb := fun _ => true) (ft := fun _ => true) hko.1 hp h1 h]
    exact aem_mark hko hv h1 hm
  · have h0 := ((N7_3Fin.valid_iff _).1 (hv.1 s)).2 m hm
    have : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact mul_ne_zero this h0.ne'

/-- **The densities of the changed profiles form a family.** -/
theorem fam3 (h74 : H74) (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) (hs : p.shrinking a b)
    (fb ft : Side → Bool) (hf : ∀ n, (pmend p fb ft (a n) (b n)).weighted k univ < ⊤)
    (hst : ∀ n, (pmend p fb ft (a n) (b n)).stationary k ((pmend p fb ft (a n) (b n)).Q k)) :
    Fam3 (p.reference k) (p.density k) (fun n => wW k p fb ft (a n) (b n)) fun n => wB k p fb ft (a n) (b n) := by
  have hP := ref_prob hko.1 hp
  have hG := ref_good hko hp h1
  have hv : ∀ n, (pmend p fb ft (a n) (b n)).valid := fun n => pmend_valid hp (hs.1 n)
  have hr : ∀ n, (pmend p fb ft (a n) (b n)).reference k = p.reference k := fun n => ref_pmend hko.1 hp h1 (hs.1 n)
  have hd : ∀ n, (pmend p fb ft (a n) (b n)).density k = fun c =>
      p.density k c * wW k p fb ft (a n) (b n) c * wB k p fb ft (a n) (b n) c := fun n =>
    funext fun c => dens_pmend h1 (hs.1 n) k c
  have ha0 : ∀ n s, 0 < a n s := fun n s => (hs.1 n s).1
  have hb0 : ∀ n s, 0 < b n s := fun n s => (hs.1 n s).1.trans (hs.1 n s).2.1
  have pT : ∀ᵐ c ∂p.reference k, 0 < p.density k c := (part_mid hko hp).mono fun c hc => hc.2
  have hpD : ∀ {c : Curve}, Good c → ∀ {s : Side} {t : ℝ}, 0 < t → 0 < sideD c (s.sign * t) := fun {c} hc {s t} ht =>
    (hc.2 s).sideD_pos (ray_mul ht)
  have pe : ∀ n s c, Good c → 0 < eW k (fb s) (ft s) (a n s) (b n s) s (p.wall s) c := fun n s c hc => by
    unfold eW
    refine mul_pos ?_ ?_ <;> split_ifs
    · exact Real.rpow_pos_of_pos (hpD hc (ha0 n s)) _
    · exact one_pos
    · exact Real.rpow_pos_of_pos (hpD hc (hb0 n s)) _
    · exact one_pos
  have pW : ∀ n c, Good c → 0 < wW k p fb ft (a n) (b n) c := fun n c hc => mul_pos (pe n _ c hc) (pe n _ c hc)
  have me : ∀ n s, AEMeasurable (eW k (fb s) (ft s) (a n s) (b n s) s (p.wall s)) (p.reference k) := fun n s => by
    unfold eW
    refine AEMeasurable.mul ?_ ?_ <;> split_ifs
    · exact (allM_aem hko hp h1 (hs.1 n) (mem_a p _ _ s)).1.pow_const _
    · exact aemeasurable_const
    · exact (allM_aem hko hp h1 (hs.1 n) (mem_b p _ _ s)).1.pow_const _
    · exact aemeasurable_const
  have mW : ∀ n, AEMeasurable (wW k p fb ft (a n) (b n)) (p.reference k) := fun n => (me n _).mul (me n _)
  have mT := aem_dens hko hp
  have mZ : ∀ n, AEMeasurable (fun c => p.density k c * wW k p fb ft (a n) (b n) c * wB k p fb ft (a n) (b n) c)
      (p.reference k) := fun n => by
    have := aem_dens hko (hv n); rwa [hr n, hd n] at this
  have uB : U1 fun n c => wB k p fb ft (a n) (b n) c := by
    have := fun s => eB_unif k (fb s) (ft s) s (u := p.wall s) (fun n => ha0 n s) (fun n => (hs.1 n s).2.1)
      (fun n => (steps_cut (hs.1 n s)).1) (fun n => (steps_cut (hs.1 n s)).2) (hs.2 s).1 (hs.2 s).2
    exact (this .left).mul (this .right)
  -- the two uniform bounds
  have hWb : ∀ L : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ n c, Good c → (∀ x ∈ allM p (a n) (b n), sideD c x ≤ L) →
      1 / K ≤ wW k p fb ft (a n) (b n) c ∧ wW k p fb ft (a n) (b n) c ≤ K := fun L => by
    obtain ⟨K₁, h1, h1'⟩ := eW_bdd k (fb .left) (ft .left) .left (p.wall .left) L
    obtain ⟨K₂, h2, h2'⟩ := eW_bdd k (fb .right) (ft .right) .right (p.wall .right) L
    refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le h1 h2, fun n c hc hD => ?_⟩
    obtain ⟨c1, c2⟩ := h1' _ _ (ha0 n _) (hb0 n _) c hc (hD _ (mem_a p _ _ _)) (hD _ (mem_b p _ _ _))
    obtain ⟨d1, d2⟩ := h2' _ _ (ha0 n _) (hb0 n _) c hc (hD _ (mem_a p _ _ _)) (hD _ (mem_b p _ _ _))
    refine ⟨?_, mul_le_mul c2 d2 (pe n _ c hc).le (by linarith)⟩
    rw [← one_div_mul_one_div]
    exact mul_le_mul c1 d1 (by positivity) (pe n _ c hc).le
  obtain ⟨n₀, B₀, hB0, hbd⟩ := exists_bounded p
  set N : ℝ := (((p.wall .left).steps.length + (p.wall .right).steps.length + 4 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  refine ⟨mT, mW, fun n => ?_, pT, fun n => hG.mono fun c hc => pW n c hc, fun ε hε => ?_, fun n => ?_,
    fun n => ?_, fun ε hε => ?_, fun ε hε => ?_, fun g hg D hD M hM => ?_⟩
  · refine ((mZ n).div (mT.mul (mW n))).congr ?_
    filter_upwards [pT, hG] with c h1 h2
    have := pW n c h2
    show p.density k c * wW k p fb ft (a n) (b n) c * wB k p fb ft (a n) (b n) c /
      (p.density k c * wW k p fb ft (a n) (b n) c) = _
    exact mul_div_cancel_left₀ _ (mul_pos h1 this).ne'
  · filter_upwards [uB ε hε] with n hn
    exact hG.mono fun c hc => hn c hc
  · have := (Q_facts hko (hv n) (hf n)).2.2.1
    rwa [hr n, hd n] at this
  · have := (Q_facts hko (hv n) (hf n)).2.2.2.1
    rwa [hr n, hd n] at this
  · -- lower tightness, under the reference law
    obtain ⟨δ, L, -, hL, h⟩ := N9_3Fin.n9_3_of @N7_3Fin.n7_3_of k hko n₀ B₀ hB0 (ε / N) (by positivity)
    obtain ⟨K, hK, hKb⟩ := hWb L
    refine ⟨K, by linarith, fun n => ?_⟩
    have h2 := list_tight (ν := p.reference k) (L := L) (ε := ε / N) (allM p (a n) (b n))
      (fun x hx => ((h (absP p) (absP_valid hp) h1 (absP_bounded hp hbd) _ (ref_stat h74 hko hp h1) x
        (allM_aem hko hp h1 (hs.1 n) hx).2).2).le)
      (A := {c | wW k p fb ft (a n) (b n) c < 1 / K}) (hG.mono fun c hc hA => by
        by_contra hcon
        push Not at hcon
        exact absurd hA (not_lt.2 (hKb n c hc hcon).1))
    refine h2.trans (le_of_eq ?_)
    rw [allM_len, ← hN]; field_simp
  · -- upper tightness, under the signed laws
    obtain ⟨δ, L, -, hL, h⟩ := N9_3Fin.n9_3_of @N7_3Fin.n7_3_of k hko (n₀ + 2) B₀ hB0 (ε / N) (by positivity)
    obtain ⟨K, hK, hKb⟩ := hWb L
    obtain ⟨K', hK', hKb'⟩ := dens_bdd k hp h1 L
    refine ⟨max K K', lt_max_of_lt_left (by linarith), .of_forall fun n => ?_⟩
    have hae : ∀ x : {x // x ∈ allM p (a n) (b n)}, ∃ D : Curve → ℝ, Measurable D ∧
        ∀ᵐ c ∂p.reference k, sideD c x = D c := fun x =>
      ⟨_, (allM_aem hko hp h1 (hs.1 n) x.2).1.measurable_mk, (allM_aem hko hp h1 (hs.1 n) x.2).1.ae_eq_mk⟩
    choose Dm hDm hDe using hae
    have hct : Countable {x // x ∈ allM p (a n) (b n)} := (List.finite_toSet (allM p (a n) (b n))).countable
    have hDe' := ae_all_iff.2 hDe
    refine ⟨⋂ x, {c | Dm x c ≤ L}, MeasurableSet.iInter fun x => measurableSet_le (hDm x) measurable_const, ?_, ?_⟩
    · filter_upwards [hG, hDe'] with c hc hc' hE
      have h3 : ∀ x ∈ allM p (a n) (b n), sideD c x ≤ L := fun x hx => by
        rw [hc' ⟨x, hx⟩]; exact mem_iInter.1 hE ⟨x, hx⟩
      exact ⟨(hKb' c hc fun s x hx => h3 x (mem_mks hx _ _)).trans (le_max_right _ _),
        (hKb n c hc h3).2.trans (le_max_left _ _)⟩
    · obtain ⟨q1, q2, q3, q4, q5⟩ := Q_facts hko (hv n) (hf n)
      rw [hr n] at q2 q3 q4 q5
      set E := ⋂ x, {c | Dm x c ≤ L} with hE
      have hEm : MeasurableSet E := MeasurableSet.iInter fun x => measurableSet_le (hDm x) measurable_const
      have h2 := list_tight (ν := (pmend p fb ft (a n) (b n)).Q k) (L := L) (ε := ε / N) (allM p (a n) (b n))
        (fun x hx => ((h _ (hv n) h1 (pmend_bounded hp hbd (hs.1 n)) _ (hst n) x
          (allM_aem hko hp h1 (hs.1 n) hx).2).2).le)
        (A := Eᶜ) (q2.ae_le (hDe'.mono fun c hc hA => by
          obtain ⟨x, hx⟩ : ∃ x, ¬ Dm x c ≤ L := by
            by_contra hcon; push Not at hcon; exact hA (mem_iInter.2 hcon)
          exact ⟨x.1, x.2, by rw [hc x]; exact not_le.1 hx⟩))
      rw [allM_len, ← hN, mul_div_cancel₀ _ hN0.ne'] at h2
      have h3 := q5 (Eᶜ.indicator 1)
      rw [integral_indicator_one hEm.compl] at h3
      rw [h3, div_le_iff₀ q4] at h2
      have h4 : ∫ c, Eᶜ.indicator 1 c * (pmend p fb ft (a n) (b n)).density k c ∂p.reference k =
          ∫ c in Eᶜ, (pmend p fb ft (a n) (b n)).density k c ∂p.reference k := by
        rw [← integral_indicator hEm.compl]
        refine integral_congr_ae (.of_forall fun c => ?_)
        by_cases hc : c ∈ Eᶜ <;> simp [hc]
      rw [h4] at h2
      simpa only [hd n] using h2
  · -- mixing
    refine mix_ends (C := M) (N9_1Fin.n9_1 k p hko hp) hG (fun n => (mW n).min aemeasurable_const) (fun n => ?_)
      (fun j c c' hc hc' hj => ?_) hg hD
    · filter_upwards [hG] with c hc
      rw [abs_of_pos (lt_min (pW n c hc) hM)]
      exact min_le_right _ _
    · have := fun s => eW_ratio hc hc' hj k (fb s) (ft s) s (p.wall s) (fun n => ha0 n s) (fun n => hb0 n s)
        (hs.2 s).1 (hs.2 s).2
      exact ((this .left).mul (this .right)).cut hM

/-- **Changing ends and letting the changes escape.** -/
theorem change_lim (h74 : H74) (hko : ordinary k) (hp : p.valid) (h1 : p.one = none) (hs : p.shrinking a b)
    (fb ft : Side → Bool) (hf : ∀ n, (pmend p fb ft (a n) (b n)).weighted k univ < ⊤)
    (hst : ∀ n, (pmend p fb ft (a n) (b n)).stationary k ((pmend p fb ft (a n) (b n)).Q k)) :
    p.weighted k univ < ⊤ ∧ Setwise atTop (fun n => (pmend p fb ft (a n) (b n)).Q k) (p.Q k) := by
  have hP := ref_prob hko.1 hp
  have hF := fam3 h74 hko hp h1 hs fb ft hf hst
  have hfin : p.weighted k univ < ⊤ := (wt_univ hko hp).2 hF.integrable
  refine ⟨hfin, fun f hfm hfb => ?_⟩
  obtain ⟨C, hC⟩ := hfb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC default)
  obtain ⟨q1, -, -, -, q5⟩ := Q_facts hko hp hfin
  set g : Curve → ℝ := fun c => (f c + C) / (2 * (C + 1)) with hg
  have hgm : Measurable g := (hfm.add_const _).div_const _
  have hg1 : ∀ c, 0 ≤ g c ∧ g c ≤ 1 := fun c => by
    have := abs_le.1 (hC c)
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hfg : ∀ (ν : Measure Curve) [IsProbabilityMeasure ν], ∫ c, f c ∂ν = 2 * (C + 1) * ∫ c, g c ∂ν - C := by
    intro ν _
    have hgi : Integrable g ν := Integrable.of_bound hgm.aestronglyMeasurable 1 (.of_forall fun c => by
      rw [Real.norm_of_nonneg (hg1 c).1]; exact (hg1 c).2)
    have e : f = fun c => 2 * (C + 1) * g c - C := by
      funext c; simp only [hg]; field_simp; ring
    conv_lhs => rw [e]
    rw [integral_sub (hgi.const_mul _) (integrable_const _), integral_const_mul]
    simp
  have key := (hF.tendsto hgm.aemeasurable (.of_forall hg1)).2
  have hv : ∀ n, (pmend p fb ft (a n) (b n)).valid := fun n => pmend_valid hp (hs.1 n)
  have e1 : ∀ n, ∫ c, g c ∂(pmend p fb ft (a n) (b n)).Q k =
      (∫ c, g c * (p.density k c * wW k p fb ft (a n) (b n) c * wB k p fb ft (a n) (b n) c) ∂p.reference k) /
        Fam3.m (p.reference k) (p.density k) (fun n => wW k p fb ft (a n) (b n))
          (fun n => wB k p fb ft (a n) (b n)) n := fun n => by
    rw [(Q_facts hko (hv n) (hf n)).2.2.2.2 g, ref_pmend hko.1 hp h1 (hs.1 n),
      show (pmend p fb ft (a n) (b n)).density k = fun c =>
        p.density k c * wW k p fb ft (a n) (b n) c * wB k p fb ft (a n) (b n) c from
        funext fun c => dens_pmend h1 (hs.1 n) k c]
    rfl
  have key2 : Tendsto (fun n => ∫ c, g c ∂(pmend p fb ft (a n) (b n)).Q k) atTop (𝓝 (∫ c, g c ∂p.Q k)) := by
    rw [q5 g]
    exact key.congr fun n => (e1 n).symm
  rw [hfg (p.Q k)]
  refine ((key2.const_mul (2 * (C + 1))).sub_const C).congr fun n => ?_
  have := (Q_facts hko (hv n) (hf n)).1
  exact (hfg _).symm

end IGBlueprint.Lib.N9_4Fin
