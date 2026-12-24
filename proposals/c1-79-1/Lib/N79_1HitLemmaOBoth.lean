import IGBlueprint.Lib.N79_1HitContactBoth

/-! # Node 79.1: `ContactGeom` with both arcs of the old edge, on the first turn (igx-s4)

Restated after igx-s1's reading. `ContactGeomB` is about an image `i tp` of the force mark of `J` on the first turn,
`tp ∈ (driver, driver+2π)`. In the upper case `tp > force` both lines are at `i tp`. In the lower case `tp < force`,
line 1 is at `i (tp-2π)`, one turn down, and line 2 is at `i tp`. Stated here: `LineOneArcT` (line 1 meets the old
edge only in the arcs of `TurnArc`, any turn), `TouchOrderB` (two lines). Proved: `contactGeomB_of` (with
`ForceImageB` of `ContactBoth`). `LowRoot` proves `PocketSample` from the first-turn form and `SelfSampleB`, which
takes the later turns.

Test at `8/3 < q < 4`, `r < qλ/2`, weight near `-2`: line 1 winds round the hole and meets the lower arc in a perfect
set; line 2 starts between that arc and line 1 moved up, so it passes through those contacts. At `r < qλ/4` it also
meets the edge on a second turn, at translates of earlier contacts. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- `A(t) = i tp` is a limit of earlier contacts of `A` with the edge, from above. -/
def ContactsAbove (A : Curve) (t tp : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ t' ∈ Ioo (t-δ) t, ∃ y ∈ Ioo tp (tp+δ), A.run t' = pt ((y:ℂ)*Complex.I)

/-- The point `i y` of the old edge is beyond the force mark after `k` turns of line 1, or on the other arc after
`k+1` turns. -/
def TurnArc (I : AnnularCut) (y : ℝ) : Prop :=
  ∃ k : ℕ, y ∈ Ioo (I.force + k*fullTurn) (I.driver + (k+1)*fullTurn) ∨
    y ∈ Ioo (I.driver - (k+1)*fullTurn) (I.force - (k+1)*fullTurn)

/-- **Stated lemma 1** (line 1 alone). It meets the old edge only in the arcs of `TurnArc`, and only if `r < 2λ`. -/
def LineOneArcT (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A →
    ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base →
      p.r < 2*lam p.q ∧ ∃ y : ℝ, TurnArc I y ∧ A.run t = pt ((y:ℂ)*Complex.I)

theorem turnArc_out {I : AnnularCut} (hI : I.force - I.driver ∈ Ioo 0 fullTurn) {y : ℝ} (h : TurnArc I y) :
    I.force < y ∨ y < I.force - fullTurn := by
  obtain ⟨k, h | h⟩ := h <;> have hk : (0:ℝ) ≤ (k:ℝ)*fullTurn := mul_nonneg (Nat.cast_nonneg k) (by linarith [hI.1, hI.2])
  · exact Or.inl (by linarith [h.1])
  · exact Or.inr (by linarith [h.2])

/-- No point of a turn arc is a translate of a point of `(driver, force)` that lies above it, nor of a point of
`(force, driver+2π)` that lies below it. -/
theorem turnArc_up {I : AnnularCut} (hI : I.force - I.driver ∈ Ioo 0 fullTurn) {tp : ℝ}
    (htp : tp ∈ Ioo I.force (I.driver+fullTurn)) {k : ℤ} (h : TurnArc I (tp + k*fullTurn))
    (hle : tp + k*fullTurn ≤ tp) : k = 0 := by
  have hft : (0:ℝ) < fullTurn := by linarith [hI.1, hI.2]
  have k0 : k ≤ 0 := by
    have : (k:ℝ)*fullTurn ≤ 0*fullTurn := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hft
  by_contra hk
  have k1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have k2 : (k:ℝ)*fullTurn ≤ (-1)*fullTurn := mul_le_mul_of_nonneg_right k1 hft.le
  obtain ⟨j, h | h⟩ := h
  · have : (0:ℝ) ≤ (j:ℝ)*fullTurn := mul_nonneg (Nat.cast_nonneg j) hft.le
    linarith [h.1, htp.2, hI.1]
  · have a : (k:ℝ) + j + 1 < 0 := by
      have : ((k:ℝ) + j + 1)*fullTurn < 0*fullTurn := by linarith [h.2, htp.1]
      exact lt_of_mul_lt_mul_right this hft.le
    have b : -1 < (k:ℝ) + j + 1 := by
      have : (-1)*fullTurn < ((k:ℝ) + j + 1)*fullTurn := by linarith [h.1, htp.2]
      exact lt_of_mul_lt_mul_right this hft.le
    have a' : k + (j:ℤ) + 1 < 0 := by exact_mod_cast a
    have b' : -1 < k + (j:ℤ) + 1 := by exact_mod_cast b
    omega

theorem turnArc_low {I : AnnularCut} (hI : I.force - I.driver ∈ Ioo 0 fullTurn) {tp : ℝ}
    (htp : tp ∈ Ioo I.driver I.force) {k : ℤ} (h : TurnArc I (tp + k*fullTurn))
    (hle : tp - fullTurn ≤ tp + k*fullTurn) : k = -1 := by
  have hft : (0:ℝ) < fullTurn := by linarith [hI.1, hI.2]
  have k0 : -1 ≤ k := by
    have : (-1)*fullTurn ≤ (k:ℝ)*fullTurn := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hft
  by_contra hk
  have k1 : (0:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
  have k2 : (0:ℝ) ≤ (k:ℝ)*fullTurn := mul_nonneg k1 hft.le
  obtain ⟨j, h | h⟩ := h
  · have a : (j:ℝ) < k := by
      have : (j:ℝ)*fullTurn < (k:ℝ)*fullTurn := by linarith [h.1, htp.2]
      exact lt_of_mul_lt_mul_right this hft.le
    have b : (k:ℝ) < j + 1 := by
      have : (k:ℝ)*fullTurn < ((j:ℝ)+1)*fullTurn := by linarith [h.2, htp.1]
      exact lt_of_mul_lt_mul_right this hft.le
    have a' : (j:ℤ) < k := by exact_mod_cast a
    have b' : k < (j:ℤ) + 1 := by exact_mod_cast b
    omega
  · have : (0:ℝ) ≤ (j:ℝ)*fullTurn := mul_nonneg (Nat.cast_nonneg j) hft.le
    linarith [h.2, htp.1, hI.2]

/-- **Stated lemma 2** (line 2 does not cross line 1, nor line 1 moved up one turn). -/
def TouchOrderB (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
    I.lineBefore p h false A → I.lineBefore p h true B → ∀ t ∈ Ioo (0:ℝ) 1, ∀ T₀ ∈ Ioo (0:ℝ) 1,
      (∀ tp ∈ Ioo I.force (I.driver+fullTurn),
        A.run t = pt ((tp:ℂ)*Complex.I) → B.run T₀ = pt ((tp:ℂ)*Complex.I) → Contacts A t tp → Contacts B T₀ tp) ∧
      (∀ tp ∈ Ioo I.driver I.force,
        A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) → B.run T₀ = pt ((tp:ℂ)*Complex.I) →
          ContactsAbove A t (tp - fullTurn) → ContactsAbove B T₀ tp)

/-- The geometry in the upper case: both lines are at `i tp`. -/
def GeomUp (I : AnnularCut) (B C A : Curve) (Φc : ℂ → ℂ) (t T₀ tp : ℝ) : Prop :=
  tp ∈ Ioo I.force (I.driver+fullTurn) ∧
  t ∈ Ioo (0:ℝ) 1 ∧ A.run t = pt ((tp:ℂ)*Complex.I) ∧ Contacts A t tp ∧
  T₀ ∈ Ioo (0:ℝ) 1 ∧ B.run T₀ = pt ((tp:ℂ)*Complex.I) ∧ Contacts B T₀ tp ∧
  (∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) → T' = T₀) ∧
  ∃ q0 > tp, ∃ η > (0:ℝ), ∀ t' ∈ Ioo (t-η) (t+η), ∀ y ∈ Ioc tp q0, A.run t' ≠ pt ((y:ℂ)*Complex.I)

/-- The geometry in the lower case: line 2 is at `i tp`, line 1 at `i (tp-2π)`. -/
def GeomLow (I : AnnularCut) (B C A : Curve) (Φc : ℂ → ℂ) (t T₀ tp : ℝ) : Prop :=
  tp ∈ Ioo I.driver I.force ∧
  t ∈ Ioo (0:ℝ) 1 ∧ A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) ∧ ContactsAbove A t (tp - fullTurn) ∧
  T₀ ∈ Ioo (0:ℝ) 1 ∧ B.run T₀ = pt ((tp:ℂ)*Complex.I) ∧ ContactsAbove B T₀ tp ∧
  (∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) → T' = T₀) ∧
  ∃ q0 < tp, ∃ η > (0:ℝ), ∀ t' ∈ Ioo (t-η) (t+η), ∀ y ∈ Ico q0 tp,
    A.run t' ≠ pt (((y - fullTurn : ℝ):ℂ)*Complex.I)

def ContactGeomB (p : PairParameters) : Prop :=
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (Φc ((J.force:ℂ)*Complex.I)).im ∈ Ioo I.driver (I.driver+fullTurn) →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C →
      p.r < 2*lam p.q ∧ ∃ t T₀ tp : ℝ, Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧
        (GeomUp I B C A Φc t T₀ tp ∨ GeomLow I B C A Φc t T₀ tp)

theorem contactGeomB_of (p : PairParameters) (h1 : LineOneArcT p) (h2 : TouchOrderB p) : ContactGeomB p := by
  intro I hI s hs K hK
  have e1 := ae_ae_of_given hK (h1 I hI)
  have e2 := ae_ae_of_given hK (h2 I hI)
  filter_upwards [e1, e2] with J g1 g2
  intro hm hs' hlaw hsep
  filter_upwards [g1, g2] with h k1 k2
  intro A T hA hG Φ hR _ _ Φc hc hne hre hfirst hct B hB C hC
  have hTI : T ∈ Ioo (0:ℝ) 1 := hG.1
  have hsepI : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hft : (0:ℝ) < fullTurn := by linarith [hsepI.1, hsepI.2]
  have F := forceImageB p I J hI hm hsep A T hA.1 hA.2.1 hA.2.2.2.1
    (fun t ht hb => by
      obtain ⟨-, y, hy, e⟩ := k1 A hA t ht hb
      exact ⟨y, turnArc_out hsepI hy, e⟩) hG Φ hR Φc hc hne hre
  obtain ⟨t, ht, k, hAt, hlim⟩ := hct
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt hTI.2⟩
  have hbase : A.run t ∈ I.base := by
    refine ⟨_, ?_, hAt.symm⟩
    show (Φc ((J.force:ℂ)*Complex.I) + (k:ℂ)*((fullTurn:ℂ)*Complex.I)).re = 0
    simp [hre]
  obtain ⟨hr2, y, hy, hAy⟩ := k1 A hA t htI hbase
  -- earlier contacts near `t`
  have near : ∀ y0 : ℝ, A.run t = pt ((y0:ℂ)*Complex.I) → ∀ δ > (0:ℝ), ∃ t' ∈ Ioo (t-δ) t, t' ∈ Ioo (0:ℝ) 1 ∧
      t' < t ∧ ∃ y' : ℝ, A.run t' = pt ((y':ℂ)*Complex.I) ∧ |y' - y0| < δ ∧ y' ≠ y0 := by
    intro y0 hAy0 δ hδ
    have hcont : ContinuousAt (fun u => value (A.run u)) t := by
      have h4 : ContinuousAt value (A.run t) := by rw [hAy0]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
      exact h4.comp (N17_2Window.continuous_run A).continuousAt
    obtain ⟨δ1, hδ1, hd⟩ := Metric.continuousAt_iff.1 hcont δ hδ
    have hm0 : max (t - min δ δ1) 0 < t :=
      max_lt (by have := lt_min hδ hδ1; linarith) htI.1
    obtain ⟨t', ht', hb⟩ := hlim _ hm0
    have ht'0 : 0 < t' := (le_max_right _ _).trans_lt ht'.1
    have ht'm : t - min δ δ1 < t' := (le_max_left _ _).trans_lt ht'.1
    have ht'I : t' ∈ Ioo (0:ℝ) 1 := ⟨ht'0, ht'.2.trans htI.2⟩
    obtain ⟨-, y', -, hAy'⟩ := k1 A hA t' ht'I hb
    have hd' : dist t' t < δ1 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht'.2])]
      linarith [min_le_right δ δ1]
    have h5 := hd hd'
    rw [hAy', hAy0, value_pt_hit, value_pt_hit, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
    refine ⟨t', ⟨by linarith [min_le_left δ δ1], ht'.2⟩, ht'I, ht'.2, y', hAy', h5, fun e => ?_⟩
    exact ht'.2.ne (hA.1 ⟨ht'0.le, ht'I.2.le⟩ ⟨htI.1.le, htI.2.le⟩ (by rw [hAy', hAy0, e]))
  -- line 2 passes through the image of the force mark
  obtain ⟨⟨T₀, hT₀, hpart⟩, -, hCs, -, hCt⟩ := hC
  have hmodJ : 0 < J.modulus := hm.2.2.2.1
  have hBrun : ∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) →
      B.run T' = pt (Φc ((J.force:ℂ)*Complex.I)) := by
    intro T' _ hp'
    have h4 : (B.part T' 1).run 0 = B.run T' := IGBlueprint.Lib.N1_1J.part_start B T' 1
    rw [← h4, hp', tail_start I J hmodJ hc C hCt hCs]
  have hT₀pos : ∀ tp : ℝ, Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I → tp ≠ I.force → T₀ ∈ Ioo (0:ℝ) 1 := by
    intro tp hΦ htpf
    refine ⟨hT₀.1.lt_of_ne fun h4 => ?_, hT₀.2⟩
    have h5 : B.run 0 = pt ((I.force:ℂ)*Complex.I) := hB.2.1
    have h6 := hBrun T₀ hT₀ hpart
    rw [← h4, h5, hΦ] at h6
    exact htpf (pt_mul_I_inj h6).symm
  have huniq : ∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) → T' = T₀ :=
    fun T' hT' hp' => hB.1 ⟨hT'.1, hT'.2.le⟩ ⟨hT₀.1, hT₀.2.le⟩
      ((hBrun T' hT' hp').trans (hBrun T₀ hT₀ hpart).symm)
  refine ⟨hr2, ?_⟩
  obtain ⟨tp, hΦ, F⟩ := F
  have him : (Φc ((J.force:ℂ)*Complex.I)).im = tp := by rw [hΦ]; simp
  rw [him] at hfirst
  have hyk : y = tp + k*fullTurn := by
    have h4 : pt ((y:ℂ)*Complex.I) = pt (((tp + k*fullTurn : ℝ) : ℂ)*Complex.I) := by
      rw [← hAy, hAt, hΦ]; push_cast; ring_nf
    exact pt_mul_I_inj h4
  have hAk : A.run t = pt (((tp + k*fullTurn : ℝ) : ℂ)*Complex.I) := by rw [hAy, hyk]
  rcases F with ⟨hF, ⟨s0, hs0, hAs0⟩, hmax⟩ | ⟨hF, ⟨s0, hs0, hAs0⟩, hmin⟩
  · have htp : tp ∈ Ioo I.force (I.driver+fullTurn) := ⟨hF, hfirst.2⟩
    have hk0 : k = 0 := turnArc_up hsepI htp (hyk ▸ hy)
      (hmax t ⟨htI.1.le, ht.2⟩ _ hAk)
    have hAtp : A.run t = pt ((tp:ℂ)*Complex.I) := by rw [hAy, hyk, hk0]; simp
    have hts : t = s0 :=
      hA.1 ⟨htI.1.le, htI.2.le⟩ ⟨hs0.1.le, hs0.2.le.trans hTI.2.le⟩ (hAtp.trans hAs0.symm)
    have htT : t < T := hts ▸ hs0.2
    have hcA : Contacts A t tp := by
      intro δ hδ
      obtain ⟨t', ht', ht'I, ht't, y', hAy', hd, hne'⟩ := near tp hAtp δ hδ
      have hle : y' ≤ tp := hmax t' ⟨ht'I.1.le, (ht't.trans htT).le⟩ y' hAy'
      exact ⟨t', ht', y', ⟨by linarith [(abs_lt.1 hd).1], lt_of_le_of_ne hle hne'⟩, hAy'⟩
    have hT₀I := hT₀pos tp hΦ htp.1.ne'
    have hBt : B.run T₀ = pt ((tp:ℂ)*Complex.I) := by rw [hBrun T₀ hT₀ hpart, hΦ]
    have hcB : Contacts B T₀ tp := (k2 A B hA hB t htI T₀ hT₀I).1 tp htp hAtp hBt hcA
    refine ⟨t, T₀, tp, hΦ, Or.inl ⟨htp, htI, hAtp, hcA, hT₀I, hBt, hcB, huniq, tp+1, by linarith,
      min t (T - t), lt_min htI.1 (by linarith), ?_⟩⟩
    intro t' ht' y' hy' e
    have h4 := min_le_left t (T - t)
    have h5 := min_le_right t (T - t)
    exact absurd (hmax t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ y' e) (not_le.2 hy'.1)
  · have htp : tp ∈ Ioo I.driver I.force := ⟨hfirst.1, hF⟩
    have hk0 : k = -1 := turnArc_low hsepI htp (hyk ▸ hy)
      (hmin t ⟨htI.1.le, ht.2⟩ _ hAk)
    have hAtp : A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) := by
      rw [hAy, hyk, hk0]; congr 1; push_cast; ring
    have hts : t = s0 :=
      hA.1 ⟨htI.1.le, htI.2.le⟩ ⟨hs0.1.le, hs0.2.le.trans hTI.2.le⟩ (hAtp.trans hAs0.symm)
    have htT : t < T := hts ▸ hs0.2
    have hcA : ContactsAbove A t (tp - fullTurn) := by
      intro δ hδ
      obtain ⟨t', ht', ht'I, ht't, y', hAy', hd, hne'⟩ := near (tp - fullTurn) hAtp δ hδ
      have hle : tp - fullTurn ≤ y' := hmin t' ⟨ht'I.1.le, (ht't.trans htT).le⟩ y' hAy'
      exact ⟨t', ht', y', ⟨lt_of_le_of_ne hle hne'.symm, by linarith [(abs_lt.1 hd).2]⟩, hAy'⟩
    have hT₀I := hT₀pos tp hΦ htp.2.ne
    have hBt : B.run T₀ = pt ((tp:ℂ)*Complex.I) := by rw [hBrun T₀ hT₀ hpart, hΦ]
    have hcB : ContactsAbove B T₀ tp := (k2 A B hA hB t htI T₀ hT₀I).2 tp htp hAtp hBt hcA
    refine ⟨t, T₀, tp, hΦ, Or.inr ⟨htp, htI, hAtp, hcA, hT₀I, hBt, hcB, huniq, tp-1, by linarith,
      min t (T - t), lt_min htI.1 (by linarith), ?_⟩⟩
    intro t' ht' y' hy' e
    have h4 := min_le_left t (T - t)
    have h5 := min_le_right t (T - t)
    have := hmin t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ _ e
    linarith [hy'.2]

end IGBlueprint.Root79Line2
