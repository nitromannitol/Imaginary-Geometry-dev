import IGBlueprint.Lib.N47_2FinPieDet
import IGBlueprint.Lib.N43_4FinTim

/-!
# Node 47.2, `PieceStep`: the last step, and one strand

`fol_final`: a curve which is followed (`Fol`), has the pieces of `PieceFresh`. `fol_strand`: the path of a stage with interior
pieces is followed by the codes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

local notation "𝕀" => unitInterval

variable {ι : Type} {A : Set Sph} {R : ι → Curve}

/-- **The pieces of a followed curve.** -/
theorem fol_final {d : Curve} (hF : Fol A d.run R) (hA : IsOpen A)
    (hi : ∀ r v : ℝ, 0 < r → v < 1 → d.run '' Icc r v ⊆ A → InjOn d.run (Icc r v)) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hin : d.run '' Icc p q ⊆ A) :
    ∃ i, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, (R i).part r t = d.part p q ∧ ∀ y ∈ Ico (0 : ℝ) r, (R i).run y ∉ (d.part p q).trace := by
  have hc := N17_2Window.continuous_run d
  have ho : IsOpen (d.run ⁻¹' A) := hA.preimage hc
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ho p (hin ⟨p, ⟨le_rfl, hpq.le⟩, rfl⟩)
  obtain ⟨ε', hε', h2⟩ := Metric.isOpen_iff.1 ho q (hin ⟨q, ⟨hpq.le, le_rfl⟩, rfl⟩)
  obtain ⟨r, hr, hrp⟩ := exists_between (max_lt hp (show p - ε < p by linarith))
  obtain ⟨v, hqv, hv⟩ := exists_between (lt_min hq (show q < q + ε' by linarith))
  obtain ⟨u, hru, hup⟩ := exists_between hrp
  have hr0 := (le_max_left _ _).trans_lt hr
  have hr1 := (le_max_right _ _).trans_lt hr
  have hv1 := hv.trans_le (min_le_left _ _)
  have hv2 := hv.trans_le (min_le_right _ _)
  have hin' : d.run '' Icc r v ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x p with h | h
    · exact h1 (show x ∈ Metric.ball p ε by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith⟩)
    rcases le_total x q with h' | h'
    · exact hin ⟨x, ⟨h, h'⟩, rfl⟩
    · exact h2 (show x ∈ Metric.ball q ε' by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [hx.2]⟩)
  have hinj := hi r v hr0 hv1 hin'
  obtain ⟨i, t, ht, v', hv', q₀, q₁, a1, a2, a3, a4, a5⟩ := hF r u v hr0 hru (hup.trans (hpq.trans hqv)) hv1 hin'
  have htp : t < p := ht.2.trans hup
  have hqv' : q < v' := hqv.trans_le hv'.1
  have hD : 0 < v' - t := by linarith
  set G₁ : ℝ → Sph := fun s => d.run (t + (v' - t) * s) with hG₁
  set G₂ : ℝ → Sph := fun s => (R i).run (q₀ + (q₁ - q₀) * s) with hG₂
  have c1 : ContinuousOn G₁ 𝕀 := (hc.comp (by fun_prop)).continuousOn
  have c2 : ContinuousOn G₂ 𝕀 := ((N17_2Window.continuous_run (R i)).comp (by fun_prop)).continuousOn
  have mem : ∀ x ∈ Icc p q, (x - t) / (v' - t) ∈ 𝕀 ∧ G₁ ((x - t) / (v' - t)) = d.run x := fun x hx =>
    ⟨⟨div_nonneg (by linarith [hx.1]) hD.le, (div_le_one hD).2 (by linarith [hx.2])⟩, by
      simp only [hG₁]; rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel]⟩
  set a := (p - t) / (v' - t) with ha
  set b := (q - t) / (v' - t) with hb
  obtain ⟨ma, ea⟩ := mem p ⟨le_rfl, hpq.le⟩
  obtain ⟨mb, eb⟩ := mem q ⟨hpq.le, le_rfl⟩
  have hpr : p ∈ Icc r v := ⟨hrp.le, (hpq.trans hqv).le⟩
  have hqr : q ∈ Icc r v := ⟨(hrp.trans hpq).le, hqv.le⟩
  have hne : d.run p ≠ d.run q := fun e => hpq.ne (hinj hpr hqr e)
  obtain ⟨σ₁, s1⟩ := N43_4Fin.exists_clock c1 ⟨a, ma, b, mb, by rw [ea, eb]; exact hne⟩
  set X := Curve.ofFun G₁ with hX
  have hXR : X = Curve.ofFun G₂ := a4
  have ne2 : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, G₂ x ≠ G₂ y := by
    by_contra hcon
    push Not at hcon
    have h3 : X.trace = G₁ '' 𝕀 := N5_2.trace_ofFun c1
    have h4 : X.trace = G₂ '' 𝕀 := by rw [hXR]; exact N5_2.trace_ofFun c2
    obtain ⟨x, hx, ex⟩ : G₁ a ∈ G₂ '' 𝕀 := by rw [← h4, h3]; exact ⟨a, ma, rfl⟩
    obtain ⟨y, hy, ey⟩ : G₁ b ∈ G₂ '' 𝕀 := by rw [← h4, h3]; exact ⟨b, mb, rfl⟩
    exact hne (by rw [← ea, ← eb, ← ex, ← ey]; exact hcon x hx y hy)
  obtain ⟨σ₂, s2⟩ := N43_4Fin.exists_clock c2 ne2
  rw [← hXR] at s2
  have hq01 : q₀ < q₁ := a2.lt_of_ne fun e => by
    obtain ⟨x, -, y, -, hxy⟩ := ne2
    exact hxy (by simp only [hG₂, e, sub_self, zero_mul])
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hD
  have hσab : σ₁ a < σ₁ b := (s1.mono hab.le).lt_of_ne fun e => hne (by rw [← ea, ← eb, ← s1.run a ma, ← s1.run b mb, e])
  -- the first time at which the ray stands at the start of the piece
  obtain ⟨α, ⟨mα, eα⟩, hα⟩ : ∃ α, IsLeast {s | s ∈ 𝕀 ∧ σ₂ s = σ₁ a} α := by
    have hcl : IsClosed {s | s ∈ 𝕀 ∧ σ₂ s = σ₁ a} := isClosed_Icc.inter (isClosed_eq s2.cont continuous_const)
    obtain ⟨x, hx, ex⟩ := s2.surj (s1.mem ma)
    exact ⟨_, hcl.isLeast_csInf ⟨x, hx, ex⟩ ⟨0, fun y hy => hy.1.1⟩⟩
  obtain ⟨β, mβ, eβ⟩ := s2.surj (s1.mem mb)
  have hαβ : α < β := not_le.1 fun e => hσab.not_ge (by rw [← eα, ← eβ]; exact s2.mono e)
  have hd : 0 < q₁ - q₀ := by linarith
  have hpart : d.part p q = X.part (σ₁ a) (σ₁ b) := by
    rw [part_of hab.le s1.cont.continuousOn (s1.mono.monotoneOn _) fun x hx => s1.run x ⟨ma.1.trans hx.1, hx.2.trans mb.2⟩]
    refine N1_2.ofFun_congr fun s _ => ?_
    simp only [hG₁]
    congr 1
    have h3 : (v' - t) * a = p - t := mul_div_cancel₀ _ hD.ne'
    have h4 : (v' - t) * b = q - t := mul_div_cancel₀ _ hD.ne'
    linear_combination (s - 1) * h3 - s * h4
  have htr : (d.part p q).trace = d.run '' Icc p q := N15_1.trace_part d hp.le hpq.le hq.le
  refine ⟨i, q₀ + (q₁ - q₀) * α, ⟨by nlinarith [mα.1], ?_⟩, q₀ + (q₁ - q₀) * β, ⟨by nlinarith, by nlinarith [mβ.2]⟩, ?_, fun y hy => ?_⟩
  · have : α < 1 := hαβ.trans_le mβ.2
    nlinarith
  · rw [hpart, ← eα, ← eβ, part_of hαβ.le s2.cont.continuousOn (s2.mono.monotoneOn _) fun x hx => s2.run x ⟨mα.1.trans hx.1, hx.2.trans mβ.2⟩]
    refine N1_2.ofFun_congr fun s _ => ?_
    simp only [hG₂]
    congr 1; ring
  · rw [htr]
    rintro ⟨x, hx, ex⟩
    rcases le_total y q₀ with h3 | h3
    · exact disjoint_left.1 a5 ⟨y, ⟨hy.1, h3⟩, rfl⟩ ⟨x, ⟨hup.le.trans hx.1, hx.2.trans hqv.le⟩, ex⟩
    · set s := (y - q₀) / (q₁ - q₀) with hs
      have es : q₀ + (q₁ - q₀) * s = y := by rw [hs, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      have hsα : s < α := by
        have h4 : (q₁ - q₀) * s < (q₁ - q₀) * α := by linarith [hy.2]
        exact lt_of_mul_lt_mul_left h4 hd.le
      have ms : s ∈ 𝕀 := ⟨div_nonneg (by linarith) hd.le, hsα.le.trans mα.2⟩
      have hlt : σ₂ s < σ₁ a := (eα ▸ s2.mono hsα.le).lt_of_ne fun e => hsα.not_ge (hα ⟨ms, e⟩)
      obtain ⟨s', ms', es'⟩ := s1.surj (s2.mem ms)
      have hs' : s' < a := not_le.1 fun e => hlt.not_ge (by rw [← es']; exact s1.mono e)
      have e5 : (R i).run y = d.run (t + (v' - t) * s') := by
        have h5 := s2.run s ms
        rw [← es', s1.run s' ms'] at h5
        rw [← es]; exact h5.symm
      have h6 : (v' - t) * s' < p - t := by
        have h7 : (v' - t) * a = p - t := mul_div_cancel₀ _ hD.ne'
        rw [← h7]; exact mul_lt_mul_of_pos_left hs' hD
      have h8 : 0 ≤ (v' - t) * s' := mul_nonneg hD.le ms'.1
      have h9 := hinj ⟨hrp.le.trans hx.1, hx.2.trans hqv.le⟩ ⟨by linarith [ht.1], by linarith [hqv]⟩ (ex.trans e5)
      linarith [hx.1]

/-- **The two parts of a curve with a joined prefix.** -/
theorem prefix_split {R d X : Curve} (hp : (d.join X).Prefix R) (hd : d.finish = X.start) (hn : d.Nontrivial) :
    ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ R.part q q' = X ∧ R.run '' Icc 0 q = d.trace := by
  obtain ⟨t, ht, he⟩ := hp
  have hJ : ∀ u ∈ 𝕀, N1_1J.joinF d X (u / 2) = d.run u := fun u hu => by
    unfold N1_1J.joinF; rw [ite_eq_left (by linarith [hu.2])]; congr 1; ring
  have hc := N1_1J.continuous_joinF hd
  obtain ⟨φ, h⟩ : ∃ φ, Clock (d.join X) (N1_1J.joinF d X) φ := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hn
    refine N43_4Fin.exists_clock hc.continuousOn ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    exact fun e => hxy ((hJ x hx).symm.trans (e.trans (hJ y hy)))
  have hh : (1 / 2 : ℝ) ∈ 𝕀 := ⟨by norm_num, by norm_num⟩
  have h2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, N1_1J.joinF d X u = X.run (2 * u - 1) := fun u hu => by
    unfold N1_1J.joinF
    split_ifs with h3
    · have : u = 1 / 2 := le_antisymm h3 hu.1
      subst this; norm_num; exact hd
    · rfl
  have hrun : ∀ u ∈ 𝕀, (d.join X).run u = R.run (t * u) := fun u hu => by rw [← he, N17_1Fin.part_run R ht hu]
  have hφ := h.mem hh
  refine ⟨t * φ (1 / 2), t, mul_nonneg ht.1 hφ.1, mul_le_of_le_one_right ht.1 hφ.2, ht.2, ?_, ?_⟩
  · have e1 : R.part (t * φ (1 / 2)) t = (d.join X).part (φ (1 / 2)) (φ 1) := by
      rw [h.one]
      refine N1_2.ofFun_congr fun s hs => ?_
      have := aff_mem hφ.2 hs
      rw [hrun _ ⟨hφ.1.trans this.1, this.2⟩]
      congr 1; ring
    rw [e1, part_of (by norm_num) h.cont.continuousOn (h.mono.monotoneOn _) fun x hx => h.run x ⟨hh.1.trans hx.1, hx.2⟩]
    refine Eq.trans (N1_2.ofFun_congr fun s hs => ?_) (N1_2.ofFun_run (N4_3Rep.hasRep X))
    rw [h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1; ring
  · have e1 : R.run '' Icc 0 (t * φ (1 / 2)) = (d.join X).run '' Icc (φ 0) (φ (1 / 2)) := by
      rw [h.zero]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hy
          exact ⟨0, ⟨le_rfl, hφ.1⟩, by rw [hrun _ mem0, mul_zero, le_antisymm hy.2 hy.1]⟩
        · have hu : y / t ∈ Icc 0 (φ (1 / 2)) := ⟨div_nonneg hy.1 h0.le, (div_le_iff₀ h0).2 (by linarith [hy.2])⟩
          exact ⟨y / t, hu, by rw [hrun _ ⟨hu.1, hu.2.trans hφ.2⟩, mul_div_cancel₀ _ h0.ne']⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨t * u, ⟨mul_nonneg ht.1 hu.1, mul_le_mul_of_nonneg_left hu.2 ht.1⟩, (hrun u ⟨hu.1, hu.2.trans hφ.2⟩).symm⟩
    rw [e1, h.image le_rfl hh.1 hh.2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h3 : 2 * u ∈ 𝕀 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨2 * u, h3, by rw [← hJ _ h3]; congr 1; ring⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hJ u hu⟩

end IGBlueprint.Lib.N47_2Fin.Pie
