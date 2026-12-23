import IGBlueprint.Lib.N37_4FinGrpIdx
import IGBlueprint.Lib.N37_4FinGrpSh
import IGBlueprint.Lib.N37_4FinGrpGl
import IGBlueprint.Lib.N37_4FinLawTwin
import IGBlueprint.Lib.N29_8GeoSamp
import IGBlueprint.Lib.N29_2Closed

/-!
# Node 37.4, `LocalStep`: two rays of the plane and a change of the field

`bump p ψ g`: the field `g + ψ` in the section of the period. `plane_link`: almost surely for `g` and `bump p ψ g` together: the second
rays have the same past as long as one of them does not visit the support of `ψ`, and if the first ray of `g` does not visit it at all, both
fields have the same first ray, and the second rays have the same crossings of the lenses off the support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3Fin
open IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N28_4Fin (Nice plaw)

variable {p : Seed} {θ : Fin 2 → ℝ} {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay}

/-- The field `g + ψ`, in the section of the period. -/
def bump (p : Seed) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (g : PlaneField) : PlaneField := (reduceField p.r (g + dirFld ⊤ ψ 1)).rep

theorem bump_ex (hp : p.good) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (g : PlaneField) :
    ∃ m : ℤ, bump p ψ g = shift (g + dirFld ⊤ ψ 1) (m * p.r) := N28_4Fin.rep_reduce_ex (r_pos hp) _

theorem bump_ac (hp : p.good) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : (plaw p).map (bump p ψ) ≪ plaw p := by
  have hr := r_pos hp
  have h1 : plaw p = (wpField p.r).map fun x => x.rep := by unfold plaw; exact N28_3.plane_background_law hp
  have hR : Measurable fun x : WPField p.r => x.rep := N21_2.measurable_rep hr
  have hB : Measurable (bump p ψ) := hR.comp ((N21_2.measurable_reduce _).comp (N25_2.measurable_add_fld _))
  have hac : (wpField p.r).map (slide (dirFld ⊤ ψ 1)) ≪ wpField p.r := by
    rw [map_slide hr ψ 1]; exact withDensity_absolutelyContinuous _ _
  rw [h1, Measure.map_map hB hR]
  have h2 : bump p ψ ∘ (fun x : WPField p.r => x.rep) = (fun x : WPField p.r => x.rep) ∘ slide (dirFld ⊤ ψ 1) := rfl
  rw [h2, ← Measure.map_map hR (measurable_slide hr _)]
  exact hac.map hR

theorem ae_bump (hp : p.good) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) {q : PlaneField → Prop} (h : ∀ᵐ g ∂plaw p, q g) :
    ∀ᵐ g ∂plaw p, q (bump p ψ g) := by
  have hr := r_pos hp
  have hB : Measurable (bump p ψ) :=
    (N21_2.measurable_rep hr).comp ((N21_2.measurable_reduce _).comp (N25_2.measurable_add_fld _))
  exact ae_of_ae_map hB.aemeasurable ((bump_ac hp ψ).ae_le h)

theorem move_bump (hp : p.good) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (g : PlaneField) (c : ℝ) :
    reduceField p.r (moveField ⊤ 0 c (bump p ψ g)) = slide (dirFld ⊤ ψ 1) (reduceField p.r (moveField ⊤ 0 c g)) := by
  obtain ⟨m, hm⟩ := bump_ex hp ψ g
  rw [slide_reduce (r_pos hp), N29_1.moveField_plane_zero, N29_1.moveField_plane_zero, hm, N25_2Pin.shift_shift, add_comm (_ * _) c,
    ← N25_2Pin.shift_shift, N28_4Fin.reduce_shift_int, shift_add]

/-- **The field of a lens off the support.** -/
theorem field_off {a : PlaneRay} (hc : N29_7Fin.Clean a) {l : Lens} {t : ℝ} (hl : l.based p t a.sequence)
    (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (hd : Disjoint l.physical (tsupport ψ.1)) (φ : ℝ) (g : PlaneField) :
    l.field p φ (g + dirFld ⊤ ψ 1) = l.field p φ g := by
  obtain ⟨P, -, h1, h2, -⟩ := hc.rule hl.1 φ
  refine N25_2.fld_ext fun χ => ?_
  rw [h2, h2]
  congr 1
  show g (P χ) + dirFld ⊤ ψ 1 (P χ) = g (P χ)
  rw [dirFld_apply, one_mul, integral_eq_zero_of_ae, add_zero]
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ l.physical
  · show _ * _ = 0
    rw [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hd hz), mul_zero]
  · show _ * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (h1 χ h), zero_mul]

theorem exitPath_congr {a b : PlaneRay} (h : a.η = b.η) (V : Window) : a.exitPath V = b.exitPath V := by
  obtain ⟨U, X, η⟩ := a
  obtain ⟨U', X', η'⟩ := b
  obtain rfl : η = η' := h
  rfl

/-- The properties of a field of the plane which are used on both sides. -/
structure Ok (p : Seed) (θ : Fin 2 → ℝ) (S : Fin 2 → PlaneField → Ray) (e : Fin 2 → PlaneField → PlaneRay) (F : WPField p.r → PlaneRay)
    (T : Set (PlanePair p)) (g : PlaneField) : Prop where
  read : ∀ i, F (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g)) = e i g
  ok : ∃ n, PairOk p θ g (fun i => S i g) (fun i => e i g) n
  al : ∃ i : ℤ, ((e 0 g).addIndex i).aligned p (moveField ⊤ 0 (θ 0 * p.σ) g) ∧ S 0 g = ((e 0 g).addIndex i).sequence
  mem : (e 0 g, reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) g)) ∈ T
  clean : N29_7Fin.Clean (e 0 g)
  pair : ∀ e₁ e₂ : PlaneRay, N29_7Fin.Fine e₁ → N29_7Fin.Fine e₂ → (S 0 g).ground = e₁.sequence →
    (S 0 g).companion (S 1 g) = e₂.sequence → Pair p (θ 0) (θ 1) e₁ e₂

theorem ae_ok (hpl : Pl p θ S e) (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) {T : Set (PlanePair p)} (hT : ∀ᵐ x ∂entrance p, x ∈ T) : ∀ᵐ g ∂plaw p, Ok p θ S e F T g := by
  have hg := pair_of_pl hpl hp
  have h1 : ∀ i, ∀ᵐ g ∂plaw p, F (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g)) = e i g := fun i => by
    have := hF.2
    rw [← (hpl.law i).2] at this
    exact ae_of_ae_map (hpl.law i).1 this
  obtain ⟨e', he', h2⟩ := N29_7Fin.sample_ray hp hk hg 0
  have h3 : ∀ᵐ g ∂plaw p, F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) g)) = e' g := by
    have := hF.2
    rw [← he'.2] at this
    exact ae_of_ae_map he'.1 this
  have h4 : ∀ᵐ g ∂plaw p, (e 0 g, reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) g)) ∈ T := by
    rw [← (hpl.law 0).2] at hT
    exact ae_of_ae_map (hpl.law 0).1 hT
  have h5 := N28_4Fin.Rk.ae_entrance_fst hp (N29_7Fin.ae_clean (@N29_5Closed.n29_5_of @N27_5Closed.n27_5 N28_2Proof.n28_2) hp hk hg hd)
  rw [← (hpl.law 0).2] at h5
  have h6 := N29_8Geo.ae_pair (@N29_2Closed.n29_1_of @N27_5Closed.n27_5 N28_2Proof.n28_2)
    (@N29_2Closed.n29_2_of @N27_5Closed.n27_5 N28_2Proof.n28_2) hp hk hg hd
  filter_upwards [ae_all_iff.2 h1, hpl.ok, h2, h3, h4, ae_of_ae_map (hpl.law 0).1 h5, h6] with g a1 a2 a3 a4 a5 a6 a7
  have a8 : e' g = e 0 g := a4.symm.trans (a1 0)
  obtain ⟨-, -, i, a9, a10⟩ := a3
  exact ⟨a1, a2, ⟨i, a8 ▸ a9, a8 ▸ a10⟩, a5, a6, a7⟩

/-- **The first ray does not visit the support**: the first rays are equal, and the grounded fields differ by `ψ`. -/
theorem ground_bump (hp : p.good) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) {F : WPField p.r → PlaneRay} {T : Set (PlanePair p)} {I : PlanePair p → ℤ}
    (hT : ∀ x ∈ T, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) → i = I x + m)
    (hT' : ∀ x ∈ T, ∀ x' ∈ T, x.1 = x'.1 → ∀ k : ℤ, (∀ᶠ j in atTop, x'.2.rep (nearTest j) = x.2.rep (nearTest j) + k * p.r) → I x' = I x + k)
    {g : PlaneField} (h : Ok p θ S e F T g) (h' : Ok p θ S e F T (bump p ψ g)) (h0 : (0 : ℂ) ∉ tsupport ψ.1)
    (he : e 0 (bump p ψ g) = e 0 g) : (S 0 (bump p ψ g)).groundField p (bump p ψ g) = (S 0 g).groundField p g + dirFld ⊤ ψ 1 := by
  have hr := r_pos hp
  obtain ⟨n, hn⟩ := h.ok
  obtain ⟨n', hn'⟩ := h'.ok
  obtain ⟨i, a1, a2⟩ := h.al
  obtain ⟨i', b1, b2⟩ := h'.al
  have hG : (S 0 g).groundIndex = -i := by rw [a2]; exact N29_7Fin.groundIndex_sequence (hn.nice 0) _
  have hG' : (S 0 (bump p ψ g)).groundIndex = -i' := by rw [b2]; exact N29_7Fin.groundIndex_sequence (hn'.nice 0) _
  obtain ⟨m₁, hm₁⟩ := bump_ex hp ψ g
  set c := θ 0 * p.σ
  obtain ⟨m, hm⟩ := N28_4Fin.rep_reduce_ex hr (moveField ⊤ 0 c g)
  obtain ⟨m', hm'⟩ := N28_4Fin.rep_reduce_ex hr (moveField ⊤ 0 c (bump p ψ g))
  have e1 : moveField ⊤ 0 c g = shift (reduceField p.r (moveField ⊤ 0 c g)).rep (((-m : ℤ) : ℝ) * p.r) := by
    rw [hm, N25_2Pin.shift_shift]
    rw [show (m : ℝ) * p.r + ((-m : ℤ) : ℝ) * p.r = 0 by push_cast; ring, N25_2Pin.shift_zero]
  have e2 : moveField ⊤ 0 c (bump p ψ g) = shift (reduceField p.r (moveField ⊤ 0 c (bump p ψ g))).rep (((-m' : ℤ) : ℝ) * p.r) := by
    rw [hm', N25_2Pin.shift_shift]
    rw [show (m' : ℝ) * p.r + ((-m' : ℤ) : ℝ) * p.r = 0 by push_cast; ring, N25_2Pin.shift_zero]
  have e3 : moveField ⊤ 0 c (bump p ψ g) = shift (moveField ⊤ 0 c g + dirFld ⊤ ψ 1) (m₁ * p.r) := by
    rw [N29_1.moveField_plane_zero, N29_1.moveField_plane_zero, hm₁, N25_2Pin.shift_shift, add_comm (_ * _) c, ← N25_2Pin.shift_shift, shift_add]
  have e4 : i = I (e 0 g, reduceField p.r (moveField ⊤ 0 c g)) + -m := hT _ h.mem i (-m) (by rw [← e1]; exact a1)
  have e5 : i' = I (e 0 (bump p ψ g), reduceField p.r (moveField ⊤ 0 c (bump p ψ g))) + -m' := hT _ h'.mem i' (-m') (by rw [← e2]; exact b1)
  have e6 : I (e 0 (bump p ψ g), reduceField p.r (moveField ⊤ 0 c (bump p ψ g))) = I (e 0 g, reduceField p.r (moveField ⊤ 0 c g)) + (m₁ + m' - m) := by
    refine hT' _ h.mem _ h'.mem he.symm _ ((near_zero h0).mono fun j hj => ?_)
    show (reduceField p.r (moveField ⊤ 0 c (bump p ψ g))).rep (nearTest j) = (reduceField p.r (moveField ⊤ 0 c g)).rep (nearTest j) + _
    have e7 : (moveField ⊤ 0 c g + dirFld ⊤ ψ 1) (nearTest j) = moveField ⊤ 0 c g (nearTest j) := by
      show moveField ⊤ 0 c g (nearTest j) + dirFld ⊤ ψ 1 (nearTest j) = _
      rw [dirFld_apply, hj, mul_zero, add_zero]
    rw [hm', hm, e3, N25_2Pin.shift_shift, N25_2Pin.shift_apply, N25_2Pin.shift_apply, e7]
    have e8 : ∫ z, nearTest j z = 1 := mass_nearTest j
    simp only [mass, e8]
    push_cast; ring
  have e9 : i' = i + m₁ := by rw [e5, e6, e4]; ring
  show shift (bump p ψ g) _ = shift g _ + _
  rw [hG, hG', e9, hm₁, N25_2Pin.shift_shift, ← shift_add]
  congr 1
  push_cast; ring

/-- **The plane part of the link.** -/
theorem plane_link (hpl : Pl p θ S e) (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ g ∂plaw p, (∀ i, Nice (e i g)) ∧ (∀ i, Nice (e i (bump p ψ g))) ∧ Ln (e 0 g) ∧
      (∀ T, (tsupport ψ.1 ⊆ ((e 1 g).trace T)ᶜ ∨ tsupport ψ.1 ⊆ ((e 1 (bump p ψ g)).trace T)ᶜ) → ∀ t ≤ T, (e 1 (bump p ψ g)).η t = (e 1 g).η t) ∧
      ((∀ T, tsupport ψ.1 ⊆ ((e 0 g).trace T)ᶜ) → ∃ i j, Pair p (θ 0) (θ 1) (e 0 g) ((e 1 g).addIndex i) ∧
        Pair p (θ 0) (θ 1) (e 0 g) ((e 1 (bump p ψ g)).addIndex j) ∧
        ∀ l : Lens, l.based p (θ 0) (e 0 g).sequence → l.scaled → Disjoint l.physical (tsupport ψ.1) →
          l.transit p (θ 1) ((e 1 g).addIndex i).sequence = l.transit p (θ 1) ((e 1 (bump p ψ g)).addIndex j).sequence) := by
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good @N27_5Closed.n27_5 N28_2Proof.n28_2 hp hk
  obtain ⟨I, T, hT, hI, hI'⟩ := exists_index hp hk
  have h1 := ae_ok hpl hp hk hd hF hT
  have h2 : ∀ i, ∀ᵐ g ∂plaw p, ∀ T, (tsupport ψ.1 ⊆ (F (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g))).outside T ∨
      tsupport ψ.1 ⊆ (F (slide (dirFld ⊤ ψ 1) (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g)))).outside T) → ∀ t ≤ T,
        (F (slide (dirFld ⊤ ψ 1) (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g)))).η t = (F (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g))).η t :=
    fun i => by
      have h3 := plane_shift hp hk hF ψ
      rw [← N28_4Fin.law_nf hp 0 (θ i * p.σ)] at h3
      exact (ae_of_ae_map (N28_4Fin.measurable_nf _ _ _).aemeasurable h3).mono fun g hg => hg.2.2
  filter_upwards [h1, ae_bump hp ψ h1, ae_all_iff.2 h2] with g h h' h3
  have h4 : ∀ i, ∀ T, (tsupport ψ.1 ⊆ ((e i g).trace T)ᶜ ∨ tsupport ψ.1 ⊆ ((e i (bump p ψ g)).trace T)ᶜ) →
      ∀ t ≤ T, (e i (bump p ψ g)).η t = (e i g).η t := fun i => by
    have := h3 i
    rw [← move_bump hp, h.read i, h'.read i] at this
    exact this
  obtain ⟨n, hn⟩ := h.ok
  obtain ⟨n', hn'⟩ := h'.ok
  have key : ∀ {g : PlaneField} {n : Fin 2 → ℤ}, PairOk p θ g (fun i => S i g) (fun i => e i g) n → Ok p θ S e F T g →
      (S 0 g).ground = (e 0 g).sequence ∧ (S 0 g).companion (S 1 g) = ((e 1 g).addIndex (n 1 - n 0)).sequence ∧
      Pair p (θ 0) (θ 1) (e 0 g) ((e 1 g).addIndex (n 1 - n 0)) := fun {g n} H h => by
    have r0 : S 0 g = ((e 0 g).addIndex (n 0)).sequence := H.ray 0
    have r1 : S 1 g = ((e 1 g).addIndex (n 1)).sequence := H.ray 1
    have c1 : (S 0 g).ground = (e 0 g).sequence := by rw [r0]; exact N29_7Fin.ground_sequence (H.nice 0) _
    have hG : (S 0 g).groundIndex = -n 0 := by rw [r0]; exact N29_7Fin.groundIndex_sequence (H.nice 0) _
    have c2 : (S 0 g).companion (S 1 g) = ((e 1 g).addIndex (n 1 - n 0)).sequence := by
      show (S 1 g).addIndex (S 0 g).groundIndex = _
      rw [hG, r1, PlaneTurn.sequence_addIndex ((e 1 g).addIndex (n 1)), PlaneTurn.addIndex_addIndex]
      rfl
    exact ⟨c1, c2, h.pair _ _ (H.fine 0) ((H.fine 1).addIndex _) c1 c2⟩
  obtain ⟨c1, c2, c3⟩ := key hn h
  obtain ⟨d1, d2, d3⟩ := key hn' h'
  refine ⟨hn.nice, hn'.nice, ln_of_pair c3, h4 1, fun hK => ?_⟩
  have h5 : e 0 (bump p ψ g) = e 0 g := by
    have h6 : (e 0 (bump p ψ g)).η = (e 0 g).η := funext fun t => h4 0 t (Or.inl (hK t)) t le_rfl
    exact N29_7Fin.eq_of_exitPath (hn'.nice 0) (hn.nice 0) fun n => exitPath_congr h6 _
  have h0 : (0 : ℂ) ∉ tsupport ψ.1 := fun h => hK 0 h (Or.inl rfl)
  have h7 := ground_bump hp ψ hI hI' h h' h0 h5
  rw [h5] at d1 d3
  refine ⟨_, _, c3, d3, fun l hl hs hd => ?_⟩
  have g1 := hn.graph l (by show l.based p (θ 0) (S 0 g).ground; rw [c1]; exact hl) hs
  have g2 := hn'.graph l (by show l.based p (θ 0) (S 0 (bump p ψ g)).ground; rw [d1]; exact hl) hs
  have g1' : l.transit p (θ 1) ((S 0 g).companion (S 1 g)) = _ := g1
  have g2' : l.transit p (θ 1) ((S 0 (bump p ψ g)).companion (S 1 (bump p ψ g))) = _ := g2
  rw [c2] at g1'
  rw [d2] at g2'
  rw [g1', g2']
  show graphPath _ _ (l.field p (θ 1) ((S 0 g).groundField p g)) = graphPath _ _ (l.field p (θ 1) ((S 0 (bump p ψ g)).groundField p (bump p ψ g)))
  rw [h7, field_off h.clean hl ψ hd]

end IGBlueprint.Lib.N37_4Fin
