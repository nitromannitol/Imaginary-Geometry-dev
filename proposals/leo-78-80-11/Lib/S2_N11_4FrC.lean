import IGBlueprint.Lib.S2_N11_4FrCOri
import IGBlueprint.Lib.N11_4CupPart

/-!
# Node 11.4, `ChartStep`: the chart of the alternative domain

`chartStep : ChartStep`. The marks `b` are read off the arc over the wall `re = r₀`, the ends `ℓ` are the ends of the
arc over the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrC

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph} {f : SphereMap}

/-- The arc over the wall with an increasing coordinate; `ε` tells which side comes first. -/
theorem wall_up (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ (k : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ k 0 = 0 ∧ StrictMonoOn k (Ioo (-(8 / 5)) (8 / 5)) ∧
      ContinuousOn k (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (k y))) = wl J r₀ (ε * y) := by
  obtain ⟨k, k0, h | h, kc, ke⟩ := wall_arc hJ D hf
  · exact ⟨k, 1, Or.inl rfl, k0, h, kc, fun y hy => by rw [one_mul]; exact ke y hy⟩
  · have hn : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → -y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := fun hy =>
      ⟨neg_lt_neg hy.2, by linarith [hy.1]⟩
    refine ⟨fun y => k (-y), -1, Or.inr rfl, by simpa using k0, fun x hx y hy hxy => h (hn hy) (hn hx) (neg_lt_neg hxy),
      kc.comp continuous_neg.continuousOn fun y hy => hn hy, fun y hy => ?_⟩
    rw [neg_one_mul]
    exact ke _ (hn hy)

/-- An increasing continuous image of an open interval is the open interval between its bounds. -/
theorem image_ioo {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hm : StrictMonoOn g (Ioo (-R) R)) (hc : ContinuousOn g (Ioo (-R) R))
    (hb : BddBelow (g '' Ioo (-R) R)) (ha : BddAbove (g '' Ioo (-R) R)) :
    g '' Ioo (-R) R = Ioo (sInf (g '' Ioo (-R) R)) (sSup (g '' Ioo (-R) R)) := by
  refine Subset.antisymm ?_ (IsConnected.Ioo_csInf_csSup_subset ((isConnected_Ioo (by linarith)).image _ hc) hb ha)
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (-R + t) / 2 ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : (t + R) / 2 ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨(csInf_le hb (mem_image_of_mem g h1)).trans_lt (hm h1 ht (by linarith [ht.1])),
    (hm ht h2 (by linarith [ht.2])).trans_le (le_csSup ha (mem_image_of_mem g h2))⟩

theorem mem_ray_right {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by simp [Side.ray, Side.sign]
theorem mem_ray_left {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by simp [Side.ray, Side.sign]

theorem exch_real {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
  push_cast
  rfl

/-- A point of the line of the chart, in the coordinate at `pole`. -/
theorem line_cases {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) (h0 : u ≠ pt 0) : ∃ t : ℝ, u = exchange (realPt t) := by
  induction u using OnePoint.rec with
  | infty =>
    refine ⟨0, ?_⟩
    rw [show realPt 0 = pt 0 by simp [realPt], N33_1Fin.exchange_zero]
    rfl
  | coe z =>
    have h1 : z.im = 0 := le_antisymm (not_lt.1 fun h => hn (mem_image_of_mem pt h)) (im_nonneg_of_mem_closure_half hu)
    have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h1])
    have h3 : z.re ≠ 0 := fun h => h0 (by show pt z = pt 0; rw [h2, h]; simp)
    refine ⟨-z.re⁻¹, ?_⟩
    rw [exch_real (neg_ne_zero.2 (inv_ne_zero h3)), inv_neg, inv_inv, neg_neg]
    show pt z = pt (z.re : ℂ)
    rw [← h2]

/-- In the coordinate at `pole`: beyond the marks means between their coordinates. -/
theorem beyond_iff {p q t : ℝ} (hp : p < 0) (hq : 0 < q) :
    (exchange (realPt t) = pole ∨ ∃ s : Side, ∃ x ∈ s.ray, exchange (realPt t) = realPt x ∧ s.select q⁻¹ (-p)⁻¹ < |x|) ↔
      t ∈ Ioo p q := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨fun _ => ⟨hp, hq⟩, fun _ => Or.inl ?_⟩
    simpa [realPt] using N33_1Fin.exchange_zero
  rw [exch_real ht]
  constructor
  · rintro (h | ⟨s, x, hx, h, h'⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    have hx' : -t⁻¹ = x := by exact_mod_cast OnePoint.coe_injective h
    subst hx'
    rw [abs_neg, abs_inv] at h'
    cases s
    · have h1 : 0 < t := inv_pos.1 (by linarith [mem_ray_left.1 hx])
      rw [abs_of_pos h1] at h'
      exact ⟨hp.trans h1, (inv_lt_inv₀ hq h1).1 h'⟩
    · have h1 : t < 0 := inv_lt_zero.1 (by linarith [mem_ray_right.1 hx])
      rw [abs_of_neg h1] at h'
      have h2 : -t < -p := (inv_lt_inv₀ (by linarith) (by linarith)).1 h'
      exact ⟨by linarith, h1.trans hq⟩
  · intro h
    right
    rcases lt_or_gt_of_ne ht with h1 | h1
    · refine ⟨.right, -t⁻¹, mem_ray_right.2 (by linarith [inv_lt_zero.2 h1]), rfl, ?_⟩
      rw [abs_neg, abs_inv, abs_of_neg h1]
      exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith [h.1])
    · refine ⟨.left, -t⁻¹, mem_ray_left.2 (by linarith [inv_pos.2 h1]), rfl, ?_⟩
      rw [abs_neg, abs_inv, abs_of_pos h1]
      exact (inv_lt_inv₀ hq h1).2 h.2

/-- The word of the chart. -/
def wd (r b : Side → ℝ) : Word :=
  ⟨[(0, r .left), (Side.left.sign * b .left, -r .left)], [(0, r .right), (Side.right.sign * b .right, -r .right)]⟩

theorem wd_ready {r b : Side → ℝ} (hr : ∀ s, -2 < r s) (hb : ∀ s, 0 < b s) : (wd r b).ready := by
  have h1 := hb .left
  have h2 := hb .right
  refine ready_of_cum0 ?_ fun s => ?_
  · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> simp [wd, Word.xL, Side.sign] at h ⊢; linarith
    · change Fin 2 at i
      fin_cases i <;> simp [wd, Word.xL, Side.sign]; linarith
    · change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> simp [wd, Word.xR, Side.sign] at h ⊢; linarith
    · change Fin 2 at i
      fin_cases i <;> simp [wd, Word.xR, Side.sign]; linarith
  · rw [cum_eq]
    have h3 : ¬ |b .left| ≤ 0 := by rw [abs_of_pos h1]; exact not_le.2 h1
    have h4 : ¬ |b .right| ≤ 0 := by rw [abs_of_pos h2]; exact not_le.2 h2
    cases s
    · simpa [wd, Word.atSide, Side.select, Side.sign, h1.ne', h3] using hr .left
    · simpa [wd, Word.atSide, Side.select, Side.sign, h2.ne', h4] using hr .right

/-- **P2, the chart of the alternative domain.** -/
theorem chartStep : ChartStep := by
  intro J hJ r₀ K₁ U S D r hr
  obtain ⟨f, hf⟩ := exists_chart hJ D
  obtain ⟨k, ε, hε, k0, km, kc, ke⟩ := wall_up hJ D hf
  obtain ⟨g, g0, gi, gc, ge⟩ := line_arc hJ D hf
  set R : ℝ := Real.exp (12 * J.L) with hRd
  have hR : 0 < R := Real.exp_pos _
  have gm := line_mono hJ D hf hR g0 gi gc ge
  have h0R : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.2 hR, hR⟩
  have m0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mp : (5 / 4 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mn : (-(5 / 4) : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have hq : 0 < k (5 / 4) := by have := km m0 mp (by norm_num); rwa [k0] at this
  have hp : k (-(5 / 4)) < 0 := by have := km mn m0 (by norm_num); rwa [k0] at this
  have hεa : ∀ y : ℝ, |ε * y| = |y| := fun y => by rcases hε with rfl | rfl <;> simp
  have hεε : ∀ y : ℝ, ε * (ε * y) = y := fun y => by rcases hε with rfl | rfl <;> simp
  have hab : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) ↔ |y| < 8 / 5 := abs_lt.symm
  set b : Side → ℝ := fun s => s.select (k (5 / 4))⁻¹ (-k (-(5 / 4)))⁻¹ with hbd
  have hb : ∀ s, 0 < b s := fun s => by
    cases s
    · exact inv_pos.2 hq
    · exact inv_pos.2 (by linarith)
  -- the marks lie over the two points of the wall
  have hbm : ∀ s : Side, ∃ y : ℝ, |y| = 5 / 4 ∧ f (realPt (s.sign * b s)) = wl J r₀ y := by
    intro s
    cases s
    · refine ⟨ε * (5 / 4), by rw [hεa]; norm_num, ?_⟩
      rw [← ke _ mp, exch_real hq.ne']
      simp [hbd, Side.select, Side.sign]
    · refine ⟨ε * (-(5 / 4)), by rw [hεa]; norm_num, ?_⟩
      rw [← ke _ mn, exch_real hp.ne]
      simp [hbd, Side.select, Side.sign, inv_neg]
  -- the arc over the line and its ends
  set V : Set ℝ := g '' Ioo (-R) R with hVd
  have hV0 : (0 : ℝ) ∈ V := ⟨0, h0R, g0⟩
  have hVc : V.OrdConnected := (isPreconnected_Ioo.image _ gc).ordConnected
  have hVo : ∀ x ∈ V, f (realPt x) ∉ half ∧ f (realPt x) ∉ K₁ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [ge t ht]
    exact ⟨line_turn _ _, line_K D (line_turn _ _) ((turn_win J).2 (abs_lt.2 ht))⟩
  have hbh : ∀ s : Side, f (realPt (s.sign * b s)) ∈ half := fun s => by
    obtain ⟨y, hy, e⟩ := hbm s
    rw [e]
    exact (wall_mem hJ D (by rw [hy]; norm_num)).1
  have hup : ∀ x ∈ V, x < b .right := fun x hx => not_le.1 fun h => by
    have h1 : b .right ∈ V := hVc.out hV0 hx ⟨(hb _).le, h⟩
    have h2 := hbh .right
    rw [show Side.right.sign * b .right = b .right from one_mul _] at h2
    exact (hVo _ h1).1 h2
  have hlo : ∀ x ∈ V, -b .left < x := fun x hx => not_le.1 fun h => by
    have h1 : -b .left ∈ V := hVc.out hx hV0 ⟨h, by linarith [hb .left]⟩
    have h2 := hbh .left
    rw [show Side.left.sign * b .left = -b .left from neg_one_mul _] at h2
    exact (hVo _ h1).1 h2
  have hBb : BddBelow V := ⟨_, fun x hx => (hlo x hx).le⟩
  have hBa : BddAbove V := ⟨_, fun x hx => (hup x hx).le⟩
  have hVI : V = Ioo (sInf V) (sSup V) := image_ioo hR gm gc hBb hBa
  set ℓ : Side → ℝ := fun s => s.select (-sInf V) (sSup V) with hℓd
  have hVℓ : V = Ioo (-ℓ .left) (ℓ .right) := by
    show V = Ioo (- -sInf V) (sSup V)
    rw [neg_neg]; exact hVI
  have hseg : ∀ x : ℝ, realPt x ∈ seg ℓ ↔ x ∈ V := fun x => by
    rw [hVℓ]
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = x := by exact_mod_cast OnePoint.coe_injective e
      exact this ▸ hy
    · exact fun h => ⟨x, h, rfl⟩
  have hshore : ∀ u ∈ closure half, u ∉ half → (f u ∉ K₁ ↔ u ∈ seg ℓ) := by
    intro u hu hn
    constructor
    · intro hK
      have h1 : f u ∉ half := (cl_cut D (im_cl hf hu) (im_out hJ D hf hu hn)).resolve_right hK
      have h2 : f u ∈ Win J := off_cut_win D hK
      have h3 := turn_cl J.e (U_cl D (im_cl hf hu))
      have h4 : J.e.turn (f u) ∉ half := fun h => h1 ((turn_mem_half J.e _).1 h)
      have h5 : J.e.turn (J.e.turn (f u)) = f u := (turnHomeo J.e).symm_apply_apply _
      obtain ⟨t, ht⟩ : ∃ t : ℝ, J.e.turn (f u) = realPt t := by
        have h6 := h2
        unfold Win at h6
        rw [near_eq_preimage] at h6
        obtain ⟨z, -, e⟩ := h6
        have e' : pt z = J.e.turn (f u) := e
        rw [← e'] at h3 h4 ⊢
        exact ⟨z.re, congrArg pt (Complex.ext rfl (by
          rw [ofReal_im]
          exact le_antisymm (not_lt.1 fun h => h4 (mem_image_of_mem pt h)) (im_nonneg_of_mem_closure_half h3)))⟩
      rw [ht] at h5
      have h7 : t ∈ Ioo (-R) R := abs_lt.1 ((turn_win J).1 (h5 ▸ h2))
      rw [uniq_off hJ D hf (line_cl (g t)) hu (by rw [ge t h7, h5]; exact hK) (by rw [ge t h7, h5]), hseg]
      exact mem_image_of_mem g h7
    · rintro ⟨x, hx, rfl⟩
      exact (hVo x (hVℓ ▸ hx)).2
  have hℓV : ∀ s : Side, s.sign * ℓ s ∉ V ∧ s.sign * ℓ s ∈ closure V := by
    have hne : V.Nonempty := ⟨0, hV0⟩
    intro s
    cases s
    · rw [show Side.left.sign * ℓ .left = sInf V by simp [hℓd, Side.sign, Side.select]]
      exact ⟨fun h => lt_irrefl _ (hVI.subset h).1, csInf_mem_closure hne hBb⟩
    · rw [show Side.right.sign * ℓ .right = sSup V by simp [hℓd, Side.sign, Side.select]]
      exact ⟨fun h => lt_irrefl _ (hVI.subset h).2, csSup_mem_closure hne hBa⟩
  have hℓh : ∀ s : Side, f (realPt (s.sign * ℓ s)) ∉ half := fun s => by
    have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have h1 : MapsTo (f ∘ realPt) V halfᶜ := fun x hx => (hVo x hx).1
    have h2 : ContinuousOn (f ∘ realPt) (closure V) := hf.1.2.comp hrc.continuousOn fun x _ => line_cl x
    have h3 := h1.closure_of_continuousOn h2 (hℓV s).2
    rwa [N17_2Far.isOpen_half.isClosed_compl.closure_eq] at h3
  refine ⟨⟨wd r b, f⟩, b, ℓ, ?_⟩
  have hreg : f '' half = U := hf.1.1.2.2.1.image_eq
  refine
    { good := ⟨wd_ready hr hb, by show Extended f half (f '' half); rw [hreg]; exact hf.1, by
        show f '' half ⊆ half
        rw [hreg]; exact U_half D⟩
      region := hreg
      launch := by
        show f (pt 0) = (J.box .free).F.endAt.turn (pt 0)
        rw [hf.2.1]
        exact congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side.symm
      goal := hf.2.2.trans D.launch.symm
      word := fun s => by cases s <;> rfl
      mark := fun s => ?_
      short := fun s => ⟨?_, ?_⟩
      shore := hshore
      edge := fun s h => ?_
      side := fun s y hy hyl => ?_
      inj := fun u hu v hv hK e => uniq_off hJ D hf hu hv hK e
      wall := fun u hu hn => ?_
      wall_inj := fun u hu v hv h e => ?_ }
  · obtain ⟨y, hy, e⟩ := hbm s
    show f (realPt (s.sign * b s)) ∈ _
    rw [e]
    rcases (abs_eq (by norm_num)).1 hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h := hV0
    rw [hVℓ] at h
    cases s
    · linarith [h.1]
    · exact h.2
  · refine lt_of_le_of_ne ?_ fun h => hℓh s (h ▸ hbh s)
    cases s
    · show -sInf V ≤ b .left
      linarith [le_csInf ⟨0, hV0⟩ fun x hx => (hlo x hx).le]
    · exact csSup_le ⟨0, hV0⟩ fun x hx => (hup x hx).le
  · have h1 := (hshore _ (line_cl _) (line_off _)).1 (line_K D (hℓh s) h)
    exact (hℓV s).1 ((hseg _).1 h1)
  · have hyV : y ∈ V := by
      have h := hV0
      rw [hVℓ] at h ⊢
      cases s
      · have h1 := mem_ray_left.1 hy
        rw [abs_of_neg h1] at hyl
        exact ⟨by linarith, h1.trans h.2⟩
      · have h1 := mem_ray_right.1 hy
        rw [abs_of_pos h1] at hyl
        exact ⟨h.1.trans h1, hyl⟩
    obtain ⟨t, ht, rfl⟩ := hyV
    have hts : t ∈ s.ray := by
      cases s
      · refine mem_ray_left.2 ((gm.lt_iff_lt ht h0R).1 ?_)
        rw [g0]; exact mem_ray_left.1 hy
      · refine mem_ray_right.2 ((gm.lt_iff_lt h0R ht).1 ?_)
        rw [g0]; exact mem_ray_right.1 hy
    show f (realPt (g t)) ∈ _
    rw [ge t ht]
    cases J.e
    · exact ⟨t, hts, rfl⟩
    · have ht0 : t ≠ 0 := by
        rintro rfl
        have : 0 < s.sign * (0 : ℝ) := hts
        simp at this
      refine ⟨-t⁻¹, ?_, (exch_real ht0).symm⟩
      cases s
      · exact mem_ray_right.2 (by linarith [inv_lt_zero.2 (mem_ray_left.1 hts)])
      · exact mem_ray_left.2 (by linarith [inv_pos.2 (mem_ray_right.1 hts)])
  · have hu0 : f u ∈ half → u ≠ pt 0 := fun h h' => turn_ne J.e (by rw [← hf.2.1, ← h']; exact h)
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, e⟩
      have e' : f u = wl J r₀ z.im := by
        refine e.symm.trans ?_
        exact congrArg _ (Complex.ext hz1 rfl)
      have hz3 : |ε * z.im| < 8 / 5 := by rw [hεa]; linarith
      have h1 : u = exchange (realPt (k (ε * z.im))) :=
        uniq_wall hJ D hf (by linarith : |z.im| < 8 / 5) (N3_2.mapsTo_exchange (line_cl _)) hu
          (by rw [ke _ (hab.2 hz3), hεε]) e'
      rw [h1]
      have h2 := abs_lt.1 (by rwa [hεa] : |ε * z.im| < 5 / 4)
      exact (beyond_iff hp hq).2 ⟨km mn (hab.2 hz3) h2.1, km (hab.2 hz3) mp h2.2⟩
    · intro h
      have h0 : u ≠ pt 0 := by
        rintro rfl
        rcases h with h | ⟨s, x, hx, h, -⟩
        · exact OnePoint.coe_ne_infty _ h
        · have h1 : (0 : ℝ) = x := by
            have : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective h
            exact_mod_cast this
          have h2 : 0 < s.sign * x := hx
          rw [← h1, mul_zero] at h2
          exact lt_irrefl _ h2
      obtain ⟨t, rfl⟩ := line_cases hu hn h0
      have h1 := (beyond_iff hp hq).1 h
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by norm_num : (-(5 / 4) : ℝ) ≤ 5 / 4)
        (kc.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) h1
      have hy' : y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨⟨r₀, ε * y⟩, ⟨rfl, by show |ε * y| < 5 / 4; rw [hεa]; exact abs_lt.2 hy⟩, (ke y hy').symm⟩
  · obtain ⟨z, ⟨hz1, hz2⟩, e'⟩ := h
    have e1 : f u = wl J r₀ z.im := by
      refine e'.symm.trans ?_
      exact congrArg _ (Complex.ext hz1 rfl)
    exact uniq_wall hJ D hf hz2 hu hv e1 (e.trans e1)

end Lib.N11_4FrC
end IGBlueprint
