import IGBlueprint.Lib.N47_2FinPieFin
import IGBlueprint.Lib.N47_2FinBan

/-!
# Node 47.2, `PieceStep`: from the half-plane of the slit to the disc

`place_eq`: the chart of a candidate is the round chart after a translation. `pieces_disc`: if the image of a walk follows curves off the
slit, then its interior pieces in the disc are stretches of the images of the longer curves, which have not met them before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "𝕀" => unitInterval

variable {ι ι' : Type} {d : Candidate} {u : ℂ}

theorem target_eq {e : ℝ} (he : e ≠ 0) (p : Sph) : targetMap e (exchange p) = exchange (translate (-(e : ℂ)⁻¹) p) := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  induction p using OnePoint.rec with
  | infty =>
    show targetMap e (exchange pole) = exchange (translate _ pole)
    rw [N59_2Fin.exchange_pole, N59_2Fin.translate_pole, N59_2Fin.exchange_pole]
    show (if (0 : ℂ) = -(e : ℂ) then pole else pt (e * 0 / (e + 0))) = pt 0
    rw [ite_eq_right fun h => he' (by rw [← neg_neg (e : ℂ), ← h, neg_zero])]
    simp
  | coe z =>
    show targetMap e (exchange (pt z)) = exchange (pt (z + -(e : ℂ)⁻¹))
    by_cases hz : z = 0
    · subst hz
      rw [N59_2Fin.exchange_zero, zero_add, N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero he')), inv_neg, neg_neg, inv_inv]
      rfl
    rw [N59_2Fin.exchange_of_ne hz]
    show (if -z⁻¹ = -(e : ℂ) then pole else pt (e * -z⁻¹ / (e + -z⁻¹))) = _
    by_cases h1 : z⁻¹ = (e : ℂ)
    · rw [ite_eq_left (congrArg Neg.neg h1), ← h1, inv_inv, add_neg_cancel, N59_2Fin.exchange_zero]
    · have h2 : (e : ℂ) * z - 1 ≠ 0 := fun h => h1 (inv_eq_of_mul_eq_one_left (by linear_combination h))
      have h3 : z + -(e : ℂ)⁻¹ = (e * z - 1) / e := by field_simp; ring
      have h4 : (e : ℂ) + -z⁻¹ = (e * z - 1) / z := by field_simp; ring
      rw [ite_eq_right fun h => h1 (neg_injective h), h3, h4, N59_2Fin.exchange_of_ne (div_ne_zero h2 he')]
      congr 1
      field_simp

/-- The place of the root of the candidate in the outward picture. -/
def root (d : Candidate) : ℝ := if d.e = pole then d.x else d.x - (value d.e).re⁻¹

/-- **The chart of a candidate is the round chart after a translation.** -/
theorem place_eq (u : ℂ) (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.place u = roundOut u ∘ translate ((root d : ℝ) : ℂ) := by
  funext p
  show roundIn u (d.frame p) = roundIn u (exchange (translate _ p))
  congr 1
  show (if d.e = pole then id else targetMap (value d.e).re) (exchange (translate (d.x : ℂ) p)) = _
  unfold root
  by_cases h : d.e = pole
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, target_eq (value_ne_zero he h0 h)]
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (z + d.x + -((value d.e).re : ℂ)⁻¹) = pt (z + ((d.x - (value d.e).re⁻¹ : ℝ) : ℂ))
      congr 1; push_cast; ring

theorem tr_half (y : ℝ) {p : Sph} : translate (y : ℂ) p ∈ half ↔ p ∈ half := by
  induction p using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z =>
    have h : ∀ w : ℂ, pt w ∈ half ↔ 0 < w.im := fun w =>
      ⟨by rintro ⟨v, hv, h⟩; rw [← OnePoint.coe_injective h]; exact hv, fun h => ⟨w, h, rfl⟩⟩
    show pt (z + y) ∈ half ↔ pt z ∈ half
    rw [h, h, Complex.add_im, Complex.ofReal_im, add_zero]

theorem tr_cl (y : ℝ) : MapsTo (translate (y : ℂ)) (closure half) (closure half) :=
  MapsTo.closure (fun _ h => (tr_half y).2 h) (N5_2.continuous_translate _)

theorem tr_inj (y : ℝ) : Function.Injective (translate (y : ℂ)) :=
  (Homeomorph.addRight (y : ℂ)).onePointCongr.injective

/-- **The pieces in the disc.** -/
theorem pieces_disc (hu : u ∈ H) (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) {ch : SphereMap} {q₀ W : Curve} (hg : N42_1Fin.Geo ch q₀)
    (hW : W.Simple) (hW0 : W.start = pt 0) (hWs : W.trace ⊆ closure half)
    (hoff : ∀ x : ℝ, x ≠ 0 → realPt x ∈ W.trace → ch (realPt x) ∉ q₀.trace) {R : ι → Curve} (hR : ∀ i, (R i).trace ⊆ half)
    {G : ι' → Curve} (hG : ∀ j, (G j).trace ⊆ closure half) (hRG : ∀ i, ∃ j, ((R i).map (translate ((root d : ℝ) : ℂ))).Prefix (G j))
    (hF : Fol (half \ q₀.trace) (W.map ch).run R) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hs : ((W.map (d.place u ∘ ch)).part p q).trace ⊆ disc) :
    ∃ j, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, ((G j).map (roundOut u)).part r t = (W.map (d.place u ∘ ch)).part p q ∧
      ∀ y ∈ Ico (0 : ℝ) r, ((G j).map (roundOut u)).run y ∉ ((W.map (d.place u ∘ ch)).part p q).trace := by
  obtain ⟨hPc, hPi, hPb, -⟩ := placeStep d u hu he h0
  set T := translate ((root d : ℝ) : ℂ) with hT
  have hTc : Continuous T := N5_2.continuous_translate _
  have hPe : d.place u = roundOut u ∘ T := place_eq u he h0
  have hrc : ContinuousOn (roundOut u) (closure half) :=
    (continuousOn_roundIn hu).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hri : InjOn (roundOut u) (closure half) :=
    (injOn_roundIn hu).comp N7_1C.exchange_injective.injOn N17_2Raw.mapsTo_exchange
  -- the image of the walk in the half-plane
  have hYs : (W.map ch).trace ⊆ closure half := by
    rw [N19_2.trace_map_eq hWs hg.cont]; exact image_subset_iff.2 fun x hx => hg.maps (hWs hx)
  have hYc : Continuous (W.map ch).run := N17_2Window.continuous_run _
  have hYK : ∀ t ∈ 𝕀, (W.map ch).run t ∈ closure half := fun t ht => hYs ⟨t, ht, rfl⟩
  have h1 : Fol (half \ T '' q₀.trace) (T ∘ (W.map ch).run) fun i => (R i).map T := by
    refine fol_map (B := half) hTc.continuousOn subset_closure (tr_inj _).injOn sdiff_subset hYc.continuousOn hYK hR (fun t _ h => ?_) hF
    exact ⟨(tr_half _).1 h.1, fun h' => h.2 ⟨_, h', rfl⟩⟩
  have h2 := fol_prefix hRG h1
  have hmem : ∀ x ∈ closure half, roundOut u x ∈ disc → x ∈ half := fun x hx h => by
    obtain ⟨y, hy, e⟩ := (bijOn_roundIn hu).surjOn h
    have h3 : y = exchange x := injOn_roundIn hu (subset_closure hy) (N17_2Raw.mapsTo_exchange hx) e
    have h4 := N17_2Raw.mapsTo_exchange_half (h3 ▸ hy)
    rwa [N3_2.exchange_exchange] at h4
  have h3 : Fol (disc \ d.place u '' q₀.trace) (roundOut u ∘ T ∘ (W.map ch).run) fun j => (G j).map (roundOut u) := by
    refine fol_map (B := closure half) hrc subset_rfl hri (sdiff_subset.trans subset_closure) (hTc.comp hYc).continuousOn
      (fun t ht => tr_cl _ (hYK t ht)) hG (fun t ht h => ⟨hmem _ (tr_cl _ (hYK t ht)) h.1, ?_⟩) h2
    rintro ⟨x, hx, e⟩
    exact h.2 ⟨x, hx, by rw [hPe]; exact congrArg (roundOut u) e⟩
  set X := W.map (d.place u ∘ ch) with hX
  have hXe : (W.map ch).map (d.place u) = X := N17_2Chart.map_map compact_chalf compact_chalf hWs hg.cont hg.maps hPc
  have h4 : Fol (disc \ d.place u '' q₀.trace) X.run fun j => (G j).map (roundOut u) := by
    rw [← hXe]
    refine fol_ofFun (hPc.comp hYc.continuousOn hYK) ?_
    have e : d.place u ∘ (W.map ch).run = roundOut u ∘ T ∘ (W.map ch).run := by rw [hPe]; rfl
    rw [e]; exact h3
  -- the image of the walk is simple
  have hseen : W.trace ⊆ N42_1Fin.Seen ch q₀ := N42_1Fin.Geo.seen_of hWs fun s x hx => hoff x (N42_1Fin.ray_ne hx)
  have hΨi : InjOn (d.place u ∘ ch) W.trace := fun x hx y hy e =>
    hg.inj_seen (hseen hx) (hseen hy) (hPi (hg.maps (hWs hx)) (hg.maps (hWs hy)) e)
  obtain ⟨σ, hσ⟩ := exists_seen ((hPc.comp hg.cont hg.maps).mono hWs) hΨi
  have hXs : X.Simple := hσ.simple.2 hW
  have hq0 : IsClosed (d.place u '' q₀.trace) :=
    ((N9_8.isClosed_trace q₀).isCompact.image_of_continuousOn (hPc.mono hg.sub)).isClosed
  have hdo : IsOpen disc := isRegion_disc.1
  rw [N15_1.trace_part X hp.le hpq.le hq.le] at hs
  refine fol_final h4 (hdo.sdiff hq0) (fun r v hr hv _ => InjOn.mono (s₂ := 𝕀) (Icc_subset_Icc hr.le hv.le) hXs) hp hpq hq ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hs (mem_image_of_mem _ hx), ?_⟩
  rintro ⟨y, hy, e⟩
  obtain ⟨x', hx', rfl⟩ := hσ.surj (y := x) ⟨hp.le.trans hx.1, hx.2.trans hq.le⟩
  have h5 : X.run (σ x') = d.place u (ch (W.run x')) := hσ.run x' hx'
  have h6 : W.run x' ∈ W.trace := ⟨x', hx', rfl⟩
  rw [h5] at e
  have h7 : y = ch (W.run x') := hPi (hg.sub hy) (hg.maps (hWs h6)) e
  have h8 := seen_tip hg (hseen h6) (h7 ▸ hy)
  have h9 : x' = 0 := hW hx' (N43_4Fin.mem0) (h8.trans hW0.symm)
  rw [h9, hσ.zero] at hx
  exact absurd hx.1 (not_le.2 hp)

end IGBlueprint.Lib.N47_2Fin.Pie
