import IGBlueprint.Lib.N11_4RdpEnd
import IGBlueprint.Lib.N11_4RrdRoot

/-!
# Node 11.4, `RearStep`: the two flanks of the alternative domain as paths

`Side2`: a path `G` from the end into the block along the physical side `t`, inside the cut of the key, with the two times of
`N11_4RrdBnk`. `side2`: it exists, for a side with a shield (`tube_shore`) and for a side without one (`wall_shore`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.R11w.Rrd IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rfl (fp bar_eq lag lag_mem shift_near shift_closure other_not_near bar_sub bey near_bey)
open IGBlueprint.Lib.N11_3Fin (I0 I1)

local notation "I" => unitInterval

/-- The same flank up to a time `τ`. -/
theorem Shore.rescale {e : End} {L n : ℝ} {F : ℝ → Sph} {Hi Lo : Set Sph} {c₁ c₂ : ℝ} (S : Shore e L n ∅ F Hi Lo c₁ c₂) {τ : ℝ}
    (hτ : c₁ < τ) (hτ1 : τ ≤ 1) : Shore e L n ∅ (fun v => F (τ * v)) Hi Lo (c₁ / τ) (c₂ / τ) := by
  have h0 : 0 < τ := (S.pos.trans_le S.le).trans hτ
  have a1 : ∀ {c u : ℝ}, u ∈ Icc 0 (c / τ) → τ * u ∈ Icc 0 c := fun hu =>
    ⟨mul_nonneg h0.le hu.1, by rw [mul_comm]; exact (le_div_iff₀ h0).1 hu.2⟩
  have a2 : ∀ {c u : ℝ}, u ∈ Ioc (c / τ) 1 → τ * u ∈ Ioc c 1 := fun hu =>
    ⟨by rw [mul_comm]; exact (div_lt_iff₀ h0).1 hu.1, by nlinarith [hu.2]⟩
  exact ⟨div_pos S.pos h0, div_le_div_of_nonneg_right S.le h0.le, (div_lt_one h0).2 hτ, fun u hu => S.near _ (a1 hu),
    fun u hu => S.high _ (a1 hu), fun u hu => S.low _ (a2 hu), fun u hu => S.below _ (a2 hu), fun p hp => hp.elim⟩

/-- With a larger low set. -/
theorem Shore.mono_low {e : End} {L n : ℝ} {F : ℝ → Sph} {Hi Lo Lo' : Set Sph} {c₁ c₂ : ℝ} (S : Shore e L n ∅ F Hi Lo c₁ c₂)
    (h : Lo ⊆ Lo') : Shore e L n ∅ F Hi Lo' c₁ c₂ :=
  ⟨S.pos, S.le, S.lt, S.near, S.high, fun u hu => h (S.low u hu), S.below, fun p hp => hp.elim⟩

/-- In the turned coordinates a physical ray is a ray, in both directions. -/
theorem turn_ray2 (e : End) (t : Side) : ∃ t' : Side,
    (∀ q ∈ closure t.physicalRay, q ≠ e.turn pole → ∃ w : ℝ, 0 ≤ t'.sign * w ∧ e.turn q = realPt w) ∧
    ∀ v : ℝ, 0 ≤ v → e.turn (realPt (t'.sign * v)) ∈ closure t.physicalRay := by
  have hray : ∀ (t : Side) (w : ℝ), 0 < t.sign * w → realPt w ∈ closure t.physicalRay := fun t w hw => subset_closure ⟨w, hw, rfl⟩
  have hz : pt 0 ∈ closure t.physicalRay := by
    have h1 : Tendsto (fun w : ℝ => realPt (t.sign * w)) (𝓝[>] 0) (𝓝 (realPt (t.sign * 0))) :=
      ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [mul_zero, N7_3Fin.realPt_zero] at h1
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ⟨_, by show 0 < t.sign * (t.sign * w); rw [sgn2]; exact hw, rfl⟩
  have hp : pole ∈ closure t.physicalRay := by
    have h1 : Tendsto (ry t) (𝓝[Ico (0:ℝ) 1] 1) (𝓝 pole) := by
      have := ((ry_cont t) 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono 1 Ico_subset_Icc_self)
      rwa [show ry t 1 = pole from ite_eq_left rfl] at this
    have hne : (𝓝[Ico (0:ℝ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    have h2 : pole ∈ closure (ry t '' Ico 0 1) := mem_closure_of_tendsto h1 (by
      filter_upwards [self_mem_nhdsWithin] with w hw using mem_image_of_mem _ hw)
    refine closure_minimal ?_ isClosed_closure h2
    rintro _ ⟨v, hv, rfl⟩
    rw [ry_lt hv.2]
    rcases hv.1.eq_or_lt with h | h
    · rw [← h, zero_div, mul_zero, N7_3Fin.realPt_zero]; exact hz
    · exact hray _ _ (by rw [sgn2]; exact div_pos h (by linarith [hv.2]))
  obtain ⟨t', ht'⟩ : ∃ t' : Side, t' = (if e = .bottom then t else t.opp) := ⟨_, rfl⟩
  cases e
  · refine ⟨t, fun q hq hne => ?_, fun v hv => ?_⟩
    · rcases N10_7.closure_physicalRay_sub t hq with rfl | ⟨w, hw, rfl⟩
      · exact absurd rfl hne
      · exact ⟨w, hw, rfl⟩
    · show realPt _ ∈ _
      rcases hv.eq_or_lt with h | h
      · rw [← h, mul_zero, N7_3Fin.realPt_zero]; exact hz
      · exact hray _ _ (by rw [sgn2]; exact h)
  · refine ⟨t.opp, fun q hq hne => ?_, fun v hv => ?_⟩
    · obtain ⟨s, hs⟩ := N11_4Rus.turn_ray .top t
      obtain ⟨w, hw, h⟩ := hs q hq hne
      refine ⟨w, ?_, h⟩
      -- the side is determined by one point of the ray
      have h1 := hs (realPt t.sign) (hray _ _ (by cases t <;> simp [Side.sign])) (by
        show realPt _ ≠ exchange pole
        rw [N33_1Fin.exchange_pole, ← N7_3Fin.realPt_zero]
        intro k
        have := Complex.ofReal_injective (OnePoint.coe_injective k)
        cases t <;> simp [Side.sign] at this)
      obtain ⟨w', hw', h'⟩ := h1
      change exchange (realPt t.sign) = _ at h'
      rw [show t.sign = t.sign * 1 by ring, exch_line (by cases t <;> simp [Side.sign])] at h'
      have h2 := Complex.ofReal_injective (OnePoint.coe_injective h')
      have : s = t.opp := by
        cases s <;> cases t <;> simp [Side.sign, Side.opp] at h2 hw' ⊢ <;> linarith
      rwa [this] at hw
    · show exchange (realPt _) ∈ _
      rcases hv.eq_or_lt with h | h
      · rw [← h, mul_zero, N7_3Fin.realPt_zero, N17_2Ends.exchange_pt_zero]; exact hp
      · rw [exch_line (mul_ne_zero (by cases t <;> simp [Side.sign, Side.opp]) h.ne')]
        refine hray _ _ ?_
        have := inv_pos.2 h
        cases t <;> simp [Side.sign, Side.opp, inv_neg] <;> linarith

variable {J : Junction} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {x : DepChord}

/-- A flank of the alternative domain, from the end into the block. -/
structure Side2 (J : Junction) (K₁ : Set Sph) (x : DepChord) (t : Side) (Hi Lo : Set Sph) (G : ℝ → Sph) (c₁ c₂ : ℝ) : Prop where
  cont : ContinuousOn G I
  inj : InjOn G I
  half : ∀ u ∈ I, G u ∈ closure half
  start : G 0 = J.e.turn (pt 0)
  fin : G 1 ∈ K₁
  far : G 1 ∉ J.e.near (-(5 * J.L))
  cut : ∀ u ∈ I, G u ∈ rcut J K₁ (x.key J)
  own : ∀ u ∈ I, G u ∈ shoreOf J (x.key J) t
  cover : shoreOf J (x.key J) t ⊆ G '' I ∪ K₁
  bars : bar J (x.key J) t ⊆ G '' I ∪ K₁
  shore : Shore J.e J.L 8 ∅ G Hi Lo c₁ c₂

open Classical in
def HiT (J : Junction) (t : Side) : Set Sph :=
  if J.e.wallValue (J.p.wall t) ≠ 0 then tHi J.e J.L 8 12 (((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L) (J.A.edge J.h t).broad
  else wHi J.e J.L 8

open Classical in
def LoT (J : Junction) (t : Side) : Set Sph :=
  if J.e.wallValue (J.p.wall t) ≠ 0 then tLo J.e J.L 8 (((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L) (J.A.edge J.h t).broad
  else wLo J.e J.L 8

theorem HiT_closed (t : Side) : IsClosed (HiT J t) := by
  unfold HiT; split_ifs
  exacts [tHi_closed _ _ _ _ _ _, wHi_closed _ _ _]

theorem LoT_closed (t : Side) : IsClosed (LoT J t) := by
  unfold LoT; split_ifs
  exacts [tLo_closed _ _ _ _ _, wLo_closed _ _ _]

theorem HiT_near (hL : 0 < J.L) (t : Side) : HiT J t ⊆ J.e.near (8 * J.L) := by
  unfold HiT; split_ifs
  · exact fun q hq => near_of_not_bey (by nlinarith) hq.1
  · exact fun q hq => near_of_not_bey (by nlinarith) hq

theorem HiT_LoT (hS : R11w.Rom.Site J .redraw) (t : Side) : Disjoint (HiT J t) (LoT J t.opp) := by
  have hJ := hS.ok
  have hL := hJ.pos
  obtain ⟨o1, o2⟩ := offs hJ
  unfold HiT LoT
  by_cases h1 : J.e.wallValue (J.p.wall t) ≠ 0 <;> by_cases h2 : J.e.wallValue (J.p.wall t.opp) ≠ 0
  · rw [ite_eq_left h1, ite_eq_left h2]
    exact tube_tube hL o1 o2 ((hJ.models.clear _ _ _ _ _ hJ.fits t h1).2.2 t.opp (by cases t <;> simp [Side.opp]) h2)
  · rw [ite_eq_left h1, ite_eq_right h2]; exact tube_wall hL
  · rw [ite_eq_right h1, ite_eq_left h2]; exact wall_tube hL
  · exfalso
    obtain ⟨s, hs⟩ := hS.active
    cases s <;> cases t <;> first | exact h1 hs | exact h2 hs

theorem pole_block (D : FreeDomain J r₀ K₁ U₀ S) : J.e.turn pole ∈ K₁ := D.far fun h => other_not_near _ _ h

/-- **The flanks.** -/
theorem side2 (hS : R11w.Rom.Site J .redraw) (D : FreeDomain J r₀ K₁ U₀ S) (ok : x.OK J .redraw r N₀ B₀) (F : FlankFacts J P x) (t : Side) :
    ∃ G c₁ c₂, Side2 J K₁ x t (HiT J t) (LoT J t) G c₁ c₂ := by
  have hJ := hS.ok
  have hL := hJ.pos
  obtain ⟨o1, o2⟩ := offs hJ
  obtain ⟨l0, l1⟩ := lag_mem hJ
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨t', h1, h2⟩ := turn_ray2 J.e t
    obtain ⟨c₁, c₂, hs⟩ := wall_shore (e := J.e) (t := t') (n := 8) (P := ∅) hL fun p (hp : p ∈ (∅ : Set Sph)) => hp.elim
    have hown : ∀ u ∈ I, wal J.e t' u ∈ closure t.physicalRay := fun u hu => by
      rcases hu.2.lt_or_eq with k | k
      · unfold wal; rw [ry_lt k]
        exact h2 _ (div_nonneg hu.1 (by linarith))
      · have k1 : IsClosed ((wal J.e t') ⁻¹' (closure t.physicalRay) ∩ I) := by
          rw [inter_comm]; exact wal_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
        have k2 : Ico (0:ℝ) 1 ⊆ (wal J.e t') ⁻¹' (closure t.physicalRay) ∩ I := fun v hv => ⟨by
          show wal J.e t' v ∈ closure t.physicalRay
          unfold wal; rw [ry_lt hv.2]
          exact h2 _ (div_nonneg hv.1 (by linarith [hv.2])), hv.1, hv.2.le⟩
        have k3 := closure_minimal k2 k1
        rw [closure_Ico zero_ne_one] at k3
        exact (k3 hu).1
    have hsh : shoreOf J (x.key J) t = closure t.physicalRay := ite_eq_left h
    have hcov : closure t.physicalRay ⊆ wal J.e t' '' I ∪ K₁ := fun q hq => by
      by_cases k : q = J.e.turn pole
      · exact Or.inr (k ▸ pole_block D)
      · exact Or.inl (wal_mem h1 hq k)
    refine ⟨wal J.e t', c₁, c₂, ⟨wal_cont, wal_inj, fun u _ => wal_half u, wal_zero, wal_one ▸ pole_block D,
      wal_one ▸ other_not_near _ _, fun u _ => N11_4Rch.mem_rcut.2 (Or.inl (Or.inl (wal_off u))), fun u hu => hsh ▸ hown u hu,
      hsh ▸ hcov, fun q hq => ?_, ?_⟩⟩
    · rcases (F.wall t h).2 hq with k | k
      · exact hcov k
      · exact Or.inr (D.far fun k' => k (N11_4Rot.near_sub J.e (by linarith) k'))
    · unfold HiT LoT
      rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h)]
      exact hs
  · obtain ⟨s, T, hF, s0, s1, hfol⟩ := flank_path hJ ok h
    obtain ⟨c₁, c₂, hs⟩ := tube_shore (s := J.a * J.L) (t := ((max J.a J.b : ℕ) : ℝ) * J.L) (n := 8) (m := 12) (P := ∅) hL le_rfl
      (abs_le.2 ⟨by linarith, o2⟩) (by nlinarith) hF s0 s1 (hJ.models.edgeThrough J.h t h)
      (fun y hy => ((hJ.central.edgeCompact J.h t h).2 y hy).2.2.2.1) hfol (hS.guard.redraw J.i J.h J.j J.a J.b hJ.fits t h).rise
      fun p (hp : p ∈ (∅ : Set Sph)) => hp.elim
    have hz : ∀ q, N11_4Rdn.zm J.e (J.a * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) q = shiftH J q := fun q => by
      show dilation _ q = dilation _ q
      congr 2; ring
    simp only [hz] at hs
    obtain ⟨τ, hτ, hbar, hτ1⟩ := bar_eq J x t
    have hct : c₁ < τ := by
      rcases hτ.2.lt_or_eq with k | k
      · by_contra k'
        have := hs.near τ ⟨hτ.1, not_lt.1 k'⟩
        exact hτ1 k (N11_4Rot.near_sub J.e (by linarith) ((shift_near J _ _).1 this))
      · rw [k]; exact hs.lt
    have hτ0 : 0 < τ := (hs.pos.trans_le hs.le).trans hct
    have hm : ∀ u ∈ I, τ * u ∈ I := fun u hu => ⟨mul_nonneg hτ0.le hu.1, by nlinarith [hu.1, hu.2, hτ.2]⟩
    have himg : (fun v => shiftH J (fp J x t (τ * v))) '' I = bar J (x.key J) t := by
      rw [hbar]
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨τ * v, ⟨mul_nonneg hτ0.le hv.1, by nlinarith [hv.2]⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v / τ, ⟨div_nonneg hv.1 hτ0.le, (div_le_one hτ0).2 hv.2⟩, ?_⟩
        show shiftH J (fp J x t (τ * (v / τ))) = _
        rw [mul_div_cancel₀ _ hτ0.ne']
    have hsh : shoreOf J (x.key J) t = bar J (x.key J) t := ite_eq_right h
    have hfar : shiftH J (fp J x t (τ * 1)) ∉ J.e.near (-(19 * J.L)) := by
      rw [mul_one, shift_near]
      rcases hτ.2.lt_or_eq with k | k
      · exact fun k' => hτ1 k (N11_4Rot.near_sub J.e (by linarith) k')
      · rw [k, hF.fin]; exact other_not_near _ _
    refine ⟨fun v => shiftH J (fp J x t (τ * v)), c₁ / τ, c₂ / τ, ⟨(shiftH J).continuous.comp_continuousOn (hF.cont.comp (by fun_prop) hm),
      fun u hu v hv k => mul_left_cancel₀ hτ0.ne' (hF.inj (hm u hu) (hm v hv) ((shiftH J).injective k)),
      fun u hu => shift_closure (hF.half _ (hm u hu)), ?_, D.far fun k => hfar (N11_4Rot.near_sub J.e (by linarith) k),
      fun k => hfar (N11_4Rot.near_sub J.e (by linarith) k),
      fun u hu => N11_4Rch.mem_rcut.2 (Or.inr ⟨t, himg ▸ mem_image_of_mem _ hu⟩), fun u hu => hsh ▸ himg ▸ mem_image_of_mem _ hu,
      by rw [hsh, himg]; exact subset_union_left, by rw [himg]; exact subset_union_left, ?_⟩⟩
    · show shiftH J (fp J x t (τ * 0)) = _
      rw [mul_zero, hF.start, ← hz]
      exact (zm_end _ _).1
    · unfold HiT LoT
      rw [ite_eq_left h, ite_eq_left h]
      exact Shore.rescale hs hct hτ.2

end IGBlueprint.Lib.N11_4Rdp
