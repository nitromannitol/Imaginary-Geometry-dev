import IGBlueprint.Lib.N62_6FinFlp
import IGBlueprint.Lib.N62_6FinGoo
import IGBlueprint.Lib.N62_6FinTwo

/-!
# Node 62.6: the sample of `frame_follow`, almost surely

`Host`: what is used about the field of the half-plane; it does not know the frame. `Guest`: what is used about the field of the frame, for a fixed
frame map. `ae_host`, `ae_guest`: both hold almost surely. `steps_of`: together they give `Steps62`, except for the step at the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts)
open IGBlueprint.Lib.N65_1Fin (Agr)

variable {k φ c₀ : ℝ} {d b : Steps} {B O : Set ℂ} {T g h : HField} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ} {F : ℂ → ℂ} {A : ℂ → ℝ} {Ξ J : Set ℝ}

/-- What is used about the field of the half-plane. -/
structure Host (k φ c₀ : ℝ) (d : Steps) (B : Set ℂ) (T : HField) (U : Set (Word × (Curve × HField))) (d₀ : ℕ → ℂ) (J : Set ℝ) (h : HField) : Prop where
  agr : Agr B h (h + T)
  tog : ∀ v : ℚ, (v:ℝ) ∈ J → Together B (d.line k v φ h) ((two c₀ c₀).line k v φ (h + T))
  facts : ∀ v : ℚ, Good (chd (two c₀ c₀) k v φ (h + T)) ∧ Rgt (chd (two c₀ c₀) k v φ (h + T)) (fun y => y ∉ ((two c₀ c₀).word k v φ).marks)
  mark : ∀ v : ℚ, ((two c₀ c₀).word k v φ, (chd (two c₀ c₀) k v φ (h + T), mvf k v φ (h + T))) ∈ U
  pair : ∀ v v' : ℚ, Pair v v' (chd (two c₀ c₀) k v φ (h + T)) (((two c₀ c₀).line k v' φ (h + T)).map (translate (-((v:ℝ):ℂ))))
  rider : ∀ v : ℚ, (v:ℝ) ∈ J → Rider k φ d d₀ h (d.line k v φ h)

/-- What is used about the field of the frame. -/
structure Guest (k φ : ℝ) (b : Steps) (U : Set (Word × (Curve × HField))) (d₀ : ℕ → ℂ) (Ξ : Set ℝ) (F : ℂ → ℂ) (A : ℂ → ℝ) (O : Set ℂ) (g : HField) : Prop where
  facts : ∀ ξ ∈ Ξ, Good (chd b k ξ φ g) ∧ Rgt (chd b k ξ φ g) (fun y => y ∉ (b.word k ξ φ).marks)
  mark : ∀ ξ ∈ Ξ, (b.word k ξ φ, (chd b k ξ φ g, mvf k ξ φ g)) ∈ U
  pair : ∀ ξ ∈ Ξ, ∀ ξ' ∈ Ξ, Pair ξ ξ' (chd b k ξ φ g) ((b.line k ξ' φ g).map (translate (-(ξ:ℂ))))
  miss : ∀ ξ ∈ Ξ, ξ ≠ 0 → realPt (-ξ) ∉ (chd b k ξ φ g).trace
  inner : ∀ ξ ∈ Ξ, ξ ≠ 0 → ∀ (Ψ : SphereMap) (σ : Side) (h : HField), Frame k Ψ F A O σ g h → ∀ (d : Steps) (L : Curve), Rider k φ d d₀ h L →
    ∀ p : ℚ × ℚ × ℚ, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty → InnerAt (ballW p) F (b.line k ξ φ g) L

theorem goes_trn {c : Curve} (hs : c.Simple) (hu : c.trace ⊆ closure half) (ξ : ℝ) :
    (c.map (translate (ξ:ℂ))).Simple ∧ (c.map (translate (ξ:ℂ))).trace ⊆ closure half := by
  refine ⟨simple_trn hs _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_mv hs (ξ:ℂ)
  obtain ⟨u, hu', rfl⟩ := hκ.surj hw
  show (c.map (translate (ξ:ℂ))).run (κ u) ∈ _
  rw [hκ.run u hu']
  exact N5_2L.translate_closure (Complex.ofReal_im ξ) (hu ⟨u, hu', rfl⟩)

theorem map_forth (c : Curve) (y : ℝ) : (c.map (translate (y : ℂ))).map (translate (-(y : ℂ))) = c := by
  rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
    (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _) (N5_2.continuous_translate _).continuousOn]
  have : translate (-(y : ℂ)) ∘ translate (y : ℂ) = id := funext fun p => trn_back _ p
  rw [this]; exact N1_1.map_id c

/-- The word of a root in a flat interval is ready. -/
theorem ready_flat (hk : 0 < k) (hd : d.valid) (hJ : IsOpen J) (hc : ∀ y ∈ J, d.value y = c₀) (hφ : |c₀ + φ * chi k| < lam k) {v : ℝ} (hv : v ∈ J) :
    (d.word k v φ).ready ∧ d.value v = c₀ := by
  have hla := N9_5Fin.lam_pos hk
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  have hn : ∀ᶠ y in 𝓝 v, d.value y = c₀ := by filter_upwards [hJ.mem_nhds hv] with y hy using hc y hy
  refine ⟨N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) fun s => ?_, hc v hv⟩
  cases s with
  | right =>
    have h := N5_2Fin.cum_right_lim hk hd v φ le_rfl
    rw [zero_add, N5_2Fin.limR_eq (nhdsWithin_le_nhds hn)] at h
    by_contra hx
    nlinarith [not_lt.1 hx]
  | left =>
    have h := N5_2Fin.cum_left_lim hk hd v φ le_rfl
    rw [neg_zero, zero_add, N5_2Fin.limL_eq (nhdsWithin_le_nhds hn)] at h
    by_contra hx
    nlinarith [not_lt.1 hx]

theorem const_legal (hk : 0 < k) (hφ : |c₀ + φ * chi k| < lam k) (v : ℝ) : ((two c₀ c₀).word k v φ).legal := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  exact two_legal hk h2 (fun _ => h2) (fun _ => h1) h1

/-- **The host, almost surely.** -/
theorem ae_host (hk : flowing k) (hd : d.valid) (hU : Marked k U) (hd₀ : denseList hWin d₀) (hJ : IsOpen J) {y₀ : ℝ} (hy₀ : y₀ ∈ J) (hc : ∀ y ∈ J, d.value y = c₀ ∧ y ∉ d.changes)
    (hφ : |c₀ + φ * chi k| < lam k) (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hBJ : ∀ z ∈ closure B, z.im = 0 → z.re ∈ J) :
    ∃ T : HField, Measurable (fun h : HField => h + T) ∧ d.law.map (fun h => h + T) ≪ (two c₀ c₀).law ∧ (∀ h, Agr B h (h + T)) ∧
      ∀ᵐ h ∂d.law, Host k φ c₀ d B T U d₀ J h := by
  have hH : ∀ i, d₀ i ∈ H := fun i => hd₀.1 ⟨i, rfl⟩
  have he := two_valid c₀ c₀
  have hval : ∀ y, (two c₀ c₀).value y = c₀ := fun y => ite_self c₀
  obtain ⟨T, t1, t2, t3, t4⟩ := ball_world hk hd he hJ hy₀ (fun y hy => (hc y hy).1.trans (hval y).symm) hB hBb hBJ
  have hw : ∀ v : ℝ, ((two c₀ c₀).word k v φ).legal := const_legal hk.1 hφ
  have hr : ∀ v : ℝ, ((two c₀ c₀).word k v φ).ready := fun v => N5_2.ready_of_legal (hw v)
  have back : ∀ {Q : HField → Prop}, (∀ᵐ h ∂(two c₀ c₀).law, Q h) → ∀ᵐ h ∂d.law, Q (h + T) := fun hQ =>
    ae_of_ae_map t2.aemeasurable (t3.ae_le hQ)
  refine ⟨T, t2, t3, t1, ?_⟩
  have a1 : ∀ v : ℚ, ∀ᵐ h ∂d.law, (v:ℝ) ∈ J → Together B (d.line k v φ h) ((two c₀ c₀).line k v φ (h + T)) := fun v => by
    by_cases hv : (v:ℝ) ∈ J
    · exact (t4 v φ (ready_flat hk.1 hd hJ (fun y hy => (hc y hy).1) hφ hv).1 (hr v)).mono fun h hh _ => hh
    · exact Eventually.of_forall fun h hh => absurd hh hv
  obtain ⟨V, hV, hVg⟩ := N62_8Fin.exists_path_carrier (k := k) ⟨hk.1, hk.2.le⟩
  have a2 : ∀ v : ℚ, ∀ᵐ h ∂d.law, (v:ℝ) ∈ J → Rider k φ d d₀ h (d.line k v φ h) := fun v => by
    by_cases hv : (v:ℝ) ∈ J
    · obtain ⟨r1, r2⟩ := ready_flat hk.1 hd hJ (fun y hy => (hc y hy).1) hφ hv
      filter_upwards [ae_rcv hk hd hH hd₀ φ, ae_fine hk hd hH φ, line_fol hk hd hd₀ (y := (v:ℝ)) (θ := φ) (fun h => (hc v hv).2 (by exact_mod_cast h))
        (by rw [r2]; exact hφ), sample_ae hk hd r1 hV] with h x1 x2 x3 x4 _
      obtain ⟨y1, y2⟩ := goes_trn (hVg _ x4).simple (hVg _ x4).upper v
      exact ⟨x1, x2, y1, y2, x3⟩
    · exact Eventually.of_forall fun h hh => absurd hh hv
  filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2, back (ae_all_iff.2 fun v : ℚ => ae_facts hk he (hw v)),
    back (ae_all_iff.2 fun v : ℚ => sample_ae hk he (hr v) hU.1),
    back (ae_all_iff.2 fun v : ℚ => ae_all_iff.2 fun v' : ℚ => ae_pair hk he (hw v) (hw v'))] with h h1 h2 h3 h4 h5
  refine ⟨t1 h, h1, h3, h4, fun v v' => ?_, h2⟩
  have := h5 v v'
  rwa [line_chd (two c₀ c₀) k v φ (h + T), map_forth] at this

/-- **The guest, almost surely.** -/
theorem ae_guest (hk : flowing k) (hb : b.valid) (hU : Marked k U) (hd₀ : denseList hWin d₀) (hΞ : Ξ.Countable) (hw : ∀ ξ ∈ Ξ, (b.word k ξ φ).legal)
    (hc : ∀ ξ ∈ Ξ, ξ ≠ 0 → ξ ∉ (b.changes : Set ℝ) ∧ |b.value ξ + φ * chi k| < lam k) (hO : IsOpen O) (hF : DifferentiableOn ℂ F (H ∩ O)) (hi : InjOn F (H ∩ O))
    (hA : Lift (H ∩ O) F A) (hm : MapsTo F (H ∩ O) H) : ∀ᵐ g ∂b.law, Guest k φ b U d₀ Ξ F A O g := by
  have hr : ∀ ξ ∈ Ξ, (b.word k ξ φ).ready := fun ξ hξ => N5_2.ready_of_legal (hw ξ hξ)
  have q : ∀ {Q : ℝ → HField → Prop}, (∀ ξ ∈ Ξ, ∀ᵐ g ∂b.law, Q ξ g) → ∀ᵐ g ∂b.law, ∀ ξ ∈ Ξ, Q ξ g := fun hQ => (ae_ball_iff hΞ).2 hQ
  filter_upwards [q fun ξ hξ => ae_facts hk hb (hw ξ hξ), q fun ξ hξ => sample_ae hk hb (hr ξ hξ) hU.1,
    q fun ξ hξ => q fun ξ' hξ' => ae_pair hk hb (hw ξ hξ) (hw ξ' hξ'),
    q fun ξ hξ => (show ∀ᵐ g ∂b.law, ξ ≠ 0 → realPt (-ξ) ∉ (chd b k ξ φ g).trace from by
      by_cases h : ξ = 0
      · exact Eventually.of_forall fun g hh => absurd h hh
      · exact (ae_miss hk hb (hw ξ hξ) (neg_ne_zero.2 h)).mono fun g hg _ => hg),
    q fun ξ hξ => (show ∀ᵐ g ∂b.law, ξ ≠ 0 → ∀ (Ψ : SphereMap) (σ : Side) (h : HField), Frame k Ψ F A O σ g h → ∀ (d : Steps) (L : Curve), Rider k φ d d₀ h L →
        ∀ p : ℚ × ℚ × ℚ, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty → InnerAt (ballW p) F (b.line k ξ φ g) L from by
      by_cases h : ξ = 0
      · exact Eventually.of_forall fun g hh => absurd h hh
      · exact (ae_innerAt hk hb hd₀ (hc ξ hξ h).1 (hc ξ hξ h).2 (hr ξ hξ) hO hF hi hA hm).mono fun g hg _ => hg)] with g h1 h2 h3 h4 h5
  refine ⟨h1, h2, fun ξ hξ ξ' hξ' => ?_, h4, h5⟩
  have := h3 ξ hξ ξ' hξ'
  rwa [line_chd b k ξ φ g, map_forth] at this

/-- The genuine points of the frame. -/
def gen (O : Set ℂ) : Set ℝ := {y | (y:ℂ) ∈ O ∧ 0 < y}

/-- **The sample of `frame_follow`.** -/
theorem steps_of {Ψ : SphereMap} (Fr : Frame k Ψ F A O .right g h) {l r : ℝ} (Ho : Host k φ c₀ d B T U d₀ J h) (Gu : Guest k φ (two l r) U d₀ Ξ F A O g)
    (hB : IsOpen B) (hBJ : ∀ z ∈ B, z.im = 0 → z.re ∈ J) (maps : MapsTo F ({z | 0 ≤ z.im} ∩ O) B) (hmo : StrictMonoOn (fun y : ℝ => (F y).re) (gen O))
    (hΞ : ∀ y ∈ gen O, (F y).re ∈ range ((↑) : ℚ → ℝ) → y ∈ Ξ) {ξ : ℝ} (hξ : ξ ∈ gen O) {v : ℚ} (hv : (v:ℝ) = (F ξ).re)
    (wall : ∀ s ∈ Ioo (0:ℝ) 1, (∀ r' ∈ Icc 0 s, translate (ξ:ℂ) ((chd (two l r) k ξ φ g).run r') ∈ shut O) → ∀ y : ℝ, (y:ℂ) ∈ O → Side.right.sign * y < 0 →
      translate (ξ:ℂ) ((chd (two l r) k ξ φ g).run s) = realPt y → Goon (img Ψ ξ (chd (two l r) k ξ φ g)) (d.line k v φ h) s) :
    Steps62 k φ Ψ F O B .right (two l r) d (two c₀ c₀) g h (h + T) U ξ v := by
  have sr : ∀ y : ℝ, Side.right.sign * y = y := fun y => one_mul y
  have hξΞ : ξ ∈ Ξ := hΞ ξ hξ ⟨v, hv⟩
  have hξ0 : ξ ≠ 0 := hξ.2.ne'
  have hF0 : ∀ y ∈ gen O, (F y).im = 0 := fun y hy => Fr.real y hy.1 (by rw [sr]; exact hy.2)
  have hJ : ∀ y ∈ gen O, (F y).re ∈ J := fun y hy => hBJ _ (maps ⟨(Complex.ofReal_im y).ge, hy.1⟩) (hF0 y hy)
  have hvJ : (v:ℝ) ∈ J := hv ▸ hJ ξ hξ
  refine ⟨hξ.1, (sr ξ).symm ▸ hξ.2, hv, hB, maps, Ho.agr, Ho.tog v hvJ, (Ho.rider v hvJ).simple, (Gu.facts ξ hξΞ).1, (Ho.facts v).1, Gu.mark ξ hξΞ, Ho.mark v,
    fun y hy h0 hne => ?_, fun a b' hab hG => ?_, ?_, ?_, fun s hs e => ?_, fun s hs hin hm => ?_, wall⟩
  · rw [sr] at h0
    exact ⟨fun h => hv ▸ hmo ⟨hy, h0⟩ hξ h, fun h => hv ▸ hmo hξ ⟨hy, h0⟩ h⟩
  · have hG' : Ioo a b' ⊆ gen O := fun x hx => ⟨(hG hx).1, by have := (hG hx).2; rwa [sr] at this⟩
    obtain ⟨p, hp⟩ := exists_between hab
    obtain ⟨q, hq⟩ := exists_between hp.2
    have hpq : p < q := hq.1
    have hp' : p ∈ Ioo a b' := hp
    have hq' : q ∈ Ioo a b' := ⟨hp.1.trans hq.1, hq.2⟩
    have hIcc : Icc p q ⊆ Ioo a b' := fun x hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
    obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn (hmo (hG' hp') (hG' hq') hpq)
    have hcont : ContinuousOn (fun y : ℝ => (F y).re) (Icc p q) :=
      Complex.continuous_re.comp_continuousOn (Fr.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨(Complex.ofReal_im x).ge, (hG' (hIcc hx)).1⟩)
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc hpq.le hcont ⟨hv1.le, hv2.le⟩
    have hxv' : (F x).re = v' := hxv
    have hxΞ : x ∈ Ξ := hΞ x (hG' (hIcc hx)) ⟨v', hxv.symm⟩
    refine ⟨x, hIcc hx, fun _ _ => ⟨Gu.pair ξ hξΞ x hxΞ, ?_, Gu.mark x hxΞ, ?_⟩⟩
    · rw [hxv']; exact Ho.pair v v'
    · rw [hxv']; exact Ho.mark v'
  · intro τ s y hs hsy hy hN hl
    refine (Gu.facts ξ hξΞ).2 τ s y hs hsy hy (fun hm => ?_) hl
    rcases (N5_2Fin.word_marks (two_valid l r) k ξ φ y).1 hm with h | h
    · rw [h, mul_zero] at hy; exact lt_irrefl _ hy
    · have h3 : 0 < y + ξ := by have := hN.2; rw [sr] at this; linarith
      rw [two_limL, two_limR, ite_eq_right (not_le.2 h3), ite_eq_right (not_lt.2 h3.le)] at h
      exact h rfl
  · intro τ s y hs hsy hy hN hl
    refine (Ho.facts v).2 τ s y hs hsy hy (fun hm => ?_) hl
    rcases (N5_2Fin.word_marks (two_valid c₀ c₀) k v φ y).1 hm with h | h
    · rw [h, mul_zero] at hy; exact lt_irrefl _ hy
    · rw [two_limL, two_limR, ite_self, ite_self] at h
      exact h rfl
  · have h1 := (Gu.facts ξ hξΞ).1
    have h2 : (chd (two l r) k ξ φ g).run s = (chd (two l r) k ξ φ g).run 0 := by
      rw [e, show (chd (two l r) k ξ φ g).run 0 = pt 0 from h1.2.1]; rfl
    exact hs.1.ne' (h1.1 ⟨hs.1.le, hs.2.le⟩ h01 h2)
  · exact goon_interior Fr (Gu.facts ξ hξΞ).1.1 hs hin hm fun p h1 h2 => Gu.inner ξ hξΞ hξ0 Ψ .right h Fr d _ (Ho.rider v hvJ) p h1 h2

end IGBlueprint.Lib.N62_6Fin
