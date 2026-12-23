import IGBlueprint.Lib.N63_6FinSde
import IGBlueprint.Lib.N63_6FinDet
import IGBlueprint.Lib.N62_2FinEnd

/-!
# Node 63.6: two stems which are read in almost all charts agree in a window

`Rdy a`: what holds for almost every sample of an arrival. `stem_agree`: in two matching windows the stems of two such arrivals agree
up to their exit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lv Xr)

/-- What holds for almost every sample of an arrival. -/
structure Rdy (a : Arrival) : Prop where
  rdb : Rdb a.k a
  wlk : ∃ q, N62_2Fin.Wlk a.z a.ray a.stem q
  geo : ∀ i, (Ray.geometry hWin a.z a.ray i).Prefix a.stem

namespace Rdy

variable {a : Arrival} (A : Rdy a)
include A

theorem start : a.stem.start = pt a.z := by obtain ⟨q, h⟩ := A.wlk; exact h.start
theorem opn : a.stem.openTrace ⊆ half := by obtain ⟨q, h⟩ := A.wlk; exact h.open_sub
theorem front : a.stem.finish ∈ frontier half := by obtain ⟨q, h⟩ := A.wlk; rw [h.finish]; exact h.front
theorem fin : a.stem.finish ∉ half := fun h => by
  have h1 := A.front
  rw [N17_2Far.isOpen_half.frontier_eq] at h1; exact h1.2 h

theorem cl (hz : a.z ∈ H) : a.stem.trace ⊆ closure half := fun y hy => by
  rcases N6_3.trace_sub _ hy with h | h | h
  · exact subset_closure (A.opn h)
  · rw [h, A.start]; exact subset_closure ⟨_, hz, rfl⟩
  · rw [h]; exact frontier_subset_closure A.front

end Rdy

/-- The chart of a window on the half-disk of radius `R`. -/
def Phi (E : SharedEnd) (G : ℂ → ℂ) (R : ℝ) : SphereMap := E.ori.toRight ∘ atInfinity fun v => G (scl R v)

section Chart

variable {E : SharedEnd} {G : ℂ → ℂ} {R : ℝ} {O : Region}

theorem Phi_pt (w : Win E G) (hR : 0 < R) {v : ℂ} (h0 : 0 ≤ v.im) (h1 : ‖v‖ < R) : Phi E G R (pt v) = E.place (pt (scl R v)) := by
  show E.ori.toRight (pt (G (scl R v))) = E.ori.toRight (E.f (pt (scl R v)))
  rw [w.eq _ ((scl_ball hR).2 (mem_ball_zero_iff.2 h1)) (by rw [scl_im]; positivity)]

theorem scl_base (hR : 0 < R) {v : ℂ} (h0 : 0 ≤ v.im) (h1 : ‖v‖ < R) : pt (scl R v) ∈ EndChart.base 2 :=
  mem_base (by rw [scl_im]; positivity) ((scl_ball hR).2 (mem_ball_zero_iff.2 h1))

theorem place_half (w : Win E G) {u : ℂ} (h0 : 0 ≤ u.im) (h1 : u ∈ ball (0:ℂ) 2) : E.place (pt u) ∈ half ↔ 0 < u.im := by
  show E.ori.toRight (E.f (pt u)) ∈ half ↔ _
  rw [toRight_half, w.eq u h1 h0]
  constructor
  · rintro ⟨y, hy, e⟩
    rcases h0.eq_or_lt with h | h
    · have h2 := w.re u h1 h.symm
      rw [← OnePoint.coe_injective e] at h2
      exact absurd h2 (ne_of_gt hy)
    · exact h
  · exact fun h => ⟨_, w.up u h1 h, rfl⟩

theorem mem_room (r : Rm E O) {x : Sph} (hx : x ∈ EndChart.base 2) : E.place x ∈ E.room O ↔ x ∈ O := by
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, e⟩; rwa [← r.inj h2 hx e]
  · exact fun h => ⟨x, ⟨h, hx⟩, rfl⟩

/-- The observed region in the scaled half-disk. -/
def Wd (O : Region) (R : ℝ) : Set Sph := pt '' {v : ℂ | 0 ≤ v.im ∧ ‖v‖ < R ∧ pt (scl R v) ∈ O}

theorem Phi_F (w : Win E G) (r : Rm E O) (hR : 0 < R) : ∀ x ∈ Hh R, Phi E G R x ∈ closure half \ E.room O ↔ x ∉ Wd O R := by
  rintro _ ⟨v, ⟨h0, h1⟩, rfl⟩
  rw [Phi_pt w hR h0 h1, Set.mem_sdiff, mem_room r (scl_base hR h0 h1)]
  constructor
  · rintro ⟨-, h⟩ ⟨v', h', e⟩
    obtain rfl := OnePoint.coe_injective e
    exact h h'.2.2
  · exact fun h => ⟨place_cl r.val (scl_base hR h0 h1), fun h' => h ⟨v, ⟨h0, h1, h'⟩, rfl⟩⟩

theorem Phi_cont (w : Win E G) (hR : 0 < R) : ContinuousOn (Phi E G R) (Hh R) := by
  refine (cont_toRight _).comp_continuousOn ((N43_1Fin.contOn_atInfinity (S := ball (0:ℂ) R) isOpen_ball ?_).mono ?_)
  · exact (w.hol.continuousOn).comp scl_diff.continuous.continuousOn fun v hv => (scl_ball hR).2 hv
  · rintro _ ⟨v, h, rfl⟩; exact ⟨v, mem_ball_zero_iff.2 h.2, rfl⟩

theorem Phi_inj (w : Win E G) (r : Rm E O) (hR : 0 < R) : InjOn (Phi E G R) (Hh R) := by
  rintro _ ⟨v, ⟨h0, h1⟩, rfl⟩ _ ⟨v', ⟨h0', h1'⟩, rfl⟩ e
  rw [Phi_pt w hR h0 h1, Phi_pt w hR h0' h1'] at e
  exact congrArg pt (scl_inj hR (OnePoint.coe_injective (r.inj (scl_base hR h0 h1) (scl_base hR h0' h1') e)))

theorem Phi_half (w : Win E G) (hR : 0 < R) : ∀ x ∈ Hh R, Phi E G R x ∈ half ↔ x ∈ half := by
  rintro _ ⟨v, ⟨h0, h1⟩, rfl⟩
  rw [Phi_pt w hR h0 h1, place_half w (by rw [scl_im]; positivity) ((scl_ball hR).2 (mem_ball_zero_iff.2 h1)), scl_im]
  constructor
  · intro h; exact ⟨v, (mul_pos_iff_of_pos_left (by positivity)).1 h, rfl⟩
  · rintro ⟨y, hy, e⟩
    rw [← OnePoint.coe_injective e]; exact mul_pos (by positivity) hy

/-- A beginning of the turned path. -/
theorem pre_turn {s : Side} {f : ℂ → ℂ} {e X : Curve} (h : (e.map (atInfinity f)).Prefix (X.map s.toRight))
    (hf : ContinuousOn (atInfinity f) e.trace) : (e.map (s.toRight ∘ atInfinity f)).Prefix X := by
  have hc := cont_toRight s
  have h1 := N60_4Fin.prefix_map (f := s.toRight) h hc.continuousOn
  have h2 : (X.map s.toRight).map s.toRight = X := by
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hc.continuousOn (mapsTo_univ _ _) hc.continuousOn,
      N17_2Chart.map_congr (g := id) (subset_univ _), N1_1.map_id]
    exact fun x _ => N1_1.toRight_invol s x
  rw [h2, N17_2Chart.map_map (N9_8.isClosed_trace e).isCompact isCompact_univ subset_rfl hf (mapsTo_univ _ _) hc.continuousOn] at h1
  exact h1

end Chart

/-- **The stems agree up to their exit; if one stays inside, so does the other.** -/
theorem stem_half {a a' : Arrival} {E E' : SharedEnd} {O : Region} (hC : Comp E E' O a a') (hk : a'.k = a.k) (hz : a.z ∈ H)
    (hz' : a'.z ∈ H) (A : Rdy a) (A' : Rdy a') :
    E.stop O a.stem = E'.stop O a'.stem ∧ (a.stem.trace ⊆ E.room O → a'.stem.trace ⊆ E'.room O) := by
  obtain ⟨r, r'⟩ := Comp_rm hC
  obtain ⟨hE, hE', hfld, hO, hb, ⟨z₀, ⟨hzO, hzh⟩, hz1, hz2⟩, -⟩ := hC
  obtain ⟨G, w⟩ := exists_win hE
  obtain ⟨G', w'⟩ := exists_win hE'
  -- the radii
  have hKc : IsCompact (closure O ∩ closure half) := (isClosed_closure.inter isClosed_closure).isCompact
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 2 ∧ ∀ v : ℂ, pt v ∈ closure O ∩ closure half → ‖v‖ ≤ ρ := by
    have h1 : IsCompact (pt ⁻¹' (closure O ∩ closure half)) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 ?_
      have h2 : pt '' (pt ⁻¹' (closure O ∩ closure half)) = closure O ∩ closure half :=
        image_preimage_eq_of_subset fun y hy => by obtain ⟨v, -, rfl⟩ := hb hy; exact ⟨v, rfl⟩
      show IsCompact (pt '' (pt ⁻¹' (closure O ∩ closure half)))
      rw [h2]; exact hKc
    obtain ⟨u, hu, rfl⟩ := hzh
    obtain ⟨m, hm, hmm⟩ := h1.exists_isMaxOn ⟨u, subset_closure hzO, subset_closure ⟨u, hu, rfl⟩⟩ continuous_norm.continuousOn
    obtain ⟨m', hm', e⟩ := hb hm
    refine ⟨‖m‖, norm_nonneg _, ?_, fun v hv => hmm hv⟩
    rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hm'
  set R : ℝ := 4 / (2 + ρ) with hRd
  have hR1 : 1 < R := by rw [hRd, lt_div_iff₀ (by linarith)]; linarith
  have hR : 0 < R := by linarith
  set s : ℝ := R / 2 * ρ with hs
  have hs1 : s < 1 := by rw [hs, hRd, div_div, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have hWs : Wd O R ⊆ pt '' hd s := by
    rintro _ ⟨v, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨v, ⟨h0, ?_⟩, rfl⟩
    have h3 := hρ (scl R v) ⟨subset_closure h2, base_sub (scl_base hR h0 h1)⟩
    rw [scl_norm hR] at h3
    rw [hs]
    calc ‖v‖ = R / 2 * (2 / R * ‖v‖) := by field_simp
      _ ≤ _ := by gcongr
  -- the seed
  obtain ⟨u, hu, rfl⟩ := hzh
  have hub : ‖u‖ < 2 := (hρ u ⟨subset_closure hzO, subset_closure ⟨u, hu, rfl⟩⟩).trans_lt hρ2
  set v₀ : ℂ := ((R / 2 : ℝ) : ℂ) * u with hv₀
  have hsv : scl R v₀ = u := by
    unfold scl; rw [hv₀, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show (2 / R * (R / 2) : ℝ) = 1 by field_simp]; simp
  have hv0 : 0 < v₀.im := by rw [hv₀, Complex.im_ofReal_mul]; exact mul_pos (by positivity) hu
  have hvR : ‖v₀‖ < R := by
    rw [hv₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc R / 2 * ‖u‖ < R / 2 * 2 := by gcongr
      _ = R := by ring
  have hv0W : pt v₀ ∈ Wd O R := ⟨v₀, ⟨hv0.le, hvR, by rw [hsv]; exact hzO⟩, rfl⟩
  have seed : ∀ {E : SharedEnd} {G : ℂ → ℂ} {z : ℂ}, Win E G → E.place (pt u) = pt z → G (scl R v₀) = sdz E.ori z := by
    intro E G z w h
    have h1 := congrArg E.ori.toRight h
    have h2 : E.ori.toRight (E.place (pt u)) = E.f (pt u) := N1_1.toRight_invol E.ori _
    rw [h2, w.eq u (mem_ball_zero_iff.2 hub) (le_of_lt hu)] at h1
    rw [hsv]
    refine OnePoint.coe_injective (h1.trans ?_)
    cases E.ori <;> rfl
  obtain ⟨l, C, hl⟩ := w.cht hE hR
  obtain ⟨l', C', hl'⟩ := w'.cht hE' hR
  have he : coordField (hCap R) (fun v => G (scl R v)) (fun v => (l v).im) (chi a.k) (E.ori.select (N43_3Fin.flip a.angleField) a.angleField) =
      coordField (hCap R) (fun v => G' (scl R v)) (fun v => (l' v).im) (chi a.k) (E'.ori.select (N43_3Fin.flip a'.angleField) a'.angleField) := by
    rw [w.field hE hR hl, w'.field hE' hR hl']
    have h1 := hfld
    unfold fieldOf at h1
    rw [hk] at h1
    exact congrArg _ h1
  have h1 := A.rdb E.ori
  have h2 := A'.rdb E'.ori
  rw [← seed w hz1] at h1
  rw [← seed w' hz2, hk] at h2
  have hct : ∀ {G : ℂ → ℂ} {E : SharedEnd} {e : Curve} {K' : Set ℂ}, Win E G → K' ⊆ halfDisk R → e.trace ⊆ pt '' K' →
      ContinuousOn (atInfinity fun v => G (scl R v)) e.trace := fun w hK he =>
    (N43_1Fin.contOn_atInfinity (S := ball (0:ℂ) R) isOpen_ball ((w.hol.continuousOn).comp scl_diff.continuous.continuousOn
      fun v hv => (scl_ball hR).2 hv)).mono (he.trans (image_mono fun v hv => (hK hv).2))
  have hst : ∀ {E : SharedEnd} {G : ℂ → ℂ} {z : ℂ}, Win E G → E.place (pt u) = pt z → pt z = Phi E G R (pt v₀) := fun w h => by
    rw [Phi_pt w hR hv0.le hvR, hsv, h]
  have D : Twn R s (Phi E G R) (Phi E' G' R) (Wd O R) (closure half \ E.room O) (closure half \ E'.room O) v₀ a.stem a'.stem := by
    refine ⟨hR1, hs1, Phi_cont w hR, Phi_cont w' hR, Phi_inj w r hR, Phi_half w hR, Phi_half w' hR, hWs, r.closed, r'.closed,
      Phi_F w r hR, Phi_F w' r' hR, hv0, hv0W, A.start.trans (hst w hz1), ?_, A.opn, A'.opn, A.fin, fun y hy hn => ?_, fun K hK hKc hKs hv => ?_⟩
    · rw [A'.start]; exact ⟨_, hz', rfl⟩
    · have h3 : y ∈ E.room O := by_contra fun h => hn ⟨A.cl hz hy, h⟩
      obtain ⟨x, ⟨hxO, hxb⟩, rfl⟩ := h3
      obtain ⟨t, ht, rfl⟩ := hxb
      have h4 : 0 ≤ t.im := (N27_6Fin.clHalf_sub ht).1
      have h5 : ‖t‖ < 2 := (hρ t ⟨subset_closure hxO, base_sub ⟨t, ht, rfl⟩⟩).trans_lt hρ2
      have h6 : scl R (((R / 2 : ℝ) : ℂ) * t) = t := by
        unfold scl; rw [← mul_assoc, ← Complex.ofReal_mul]
        rw [show (2 / R * (R / 2) : ℝ) = 1 by field_simp]; simp
      have h7 : 0 ≤ (((R / 2 : ℝ) : ℂ) * t).im := by rw [Complex.im_ofReal_mul]; positivity
      have h8 : ‖((R / 2 : ℝ) : ℂ) * t‖ < R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc R / 2 * ‖t‖ < R / 2 * 2 := by gcongr
          _ = R := by ring
      exact ⟨_, ⟨_, ⟨h7, h8, by rw [h6]; exact hxO⟩, rfl⟩, by rw [Phi_pt w hR h7 h8, h6]⟩
    · obtain ⟨e, K', k1, k2, k3, k4, k5, k6⟩ := common hR1 C C' h1 h2 he hK hKc hKs hv
      exact ⟨e, K', k1, k2, k3, k4, pre_turn k5 (hct w k2 k3), pre_turn k6 (hct w' k2 k3)⟩
  obtain ⟨S, s1, s2, s3, s4⟩ := D.exit
  have hsH := Twn.hd_sub hR1 hs1
  have hback : ∀ {E : SharedEnd} {G : ℂ → ℂ}, Win E G → Rm E O → (S.map (Phi E G R)).map E.inv = S.map (atInfinity (scl R)) := by
    intro E G w r
    have h3 : MapsTo (Phi E G R) (pt '' hd s) (E.place '' EndChart.base 2) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [Phi_pt w hR hv.1 (hv.2.trans_lt (hs1.trans hR1))]
      exact ⟨_, scl_base hR hv.1 (hv.2.trans_lt (hs1.trans hR1)), rfl⟩
    rw [N17_2Chart.map_map (Twn.hd_cpt s) r.img_compact s1 ((Phi_cont w hR).mono hsH) h3 r.inv_cont]
    refine N17_2Chart.map_congr s1 ?_
    rintro _ ⟨v, hv, rfl⟩
    show E.inv (Phi E G R (pt v)) = _
    rw [Phi_pt w hR hv.1 (hv.2.trans_lt (hs1.trans hR1)), r.inv_place (scl_base hR hv.1 (hv.2.trans_lt (hs1.trans hR1)))]
    rfl
  refine ⟨?_, fun hin => ?_⟩
  · rw [Rm.stop_eq (A.cl hz), Rm.stop_eq (A'.cl hz'), ← s2, ← s3, hback w r, hback w' r']
  · obtain ⟨t1, -, t3⟩ := s4 ((Rm.disj_iff (A.cl hz)).2 hin)
    rw [← t3, (N7_4Fin.map_facts' ((Phi_cont w' hR).mono (s1.trans hsH))).2.2]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, ⟨h0, h1, h3⟩, rfl⟩ := t1 hx
    rw [Phi_pt w' hR h0 h1]
    exact (mem_room r' (scl_base hR h0 h1)).2 h3

end IGBlueprint.Lib.N63_6Fin
