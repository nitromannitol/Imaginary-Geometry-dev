import IGBlueprint.Lib.N11_4RtmTwn

/-! # Node 11.4: `MidPartS` from the middle comparison for flanks which are simple half chords

`N11_4Rtw.midPartS_of` over the new words `MiddleTrimAtS .redraw`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rtw
open IGBlueprint.Lib.N11_4Rgd (mcd)

variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {A : Scheme} {L D D₀ D₁ : ℝ} {C : Copy A} {V : Set (Rec × Curve)} {W : Rec → Walks}
  {X : Rec × Curve → ChordData}

/-- What `famStep` gives for the constants of `Mid3S`. -/
def Fam3S (Q : Mid3S k p J₀ J₁) (M : ℝ) (Rad : ℝ → ℝ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (C : Z → Comparison 3), Ana V →
    (∀ z ∈ V, Comparison.validW (C z) Q.N Q.B Q.δ) → Fam V C → ∀ (R₀ R₁ : Kernel Z Curve) [IsFiniteKernel R₀] [IsFiniteKernel R₁],
    (∀ z ∈ V, (C z).law k false = R₀ z) → (∀ z ∈ V, (C z).law k true = R₁ z) →
    ∃ (g : Z × Curve → ℝ) (G : Set (Z × Curve)), Measurable g ∧ Ana G ∧
      (∀ y ∈ G, y.1 ∈ V ∧ |g y| ≤ M ∧ y.2.trace ⊆ closure half) ∧
      (∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e)) ∧
      (∀ z ∈ V, ∀ᵐ e ∂(C z).law k false, (z, e) ∈ G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ y ∈ G, ∀ y' ∈ G, (∀ t, TwinAt (Rad ε) ((C y.1).A t) ((C y'.1).A t) y.2 y'.2) → |g y - g y'| ≤ ε

/-- The middle for one copy at one height. -/
theorem mid_one (hk : ordinary k) (Q : Mid3S k p J₀ J₁) {M : ℝ} {Rad : ℝ → ℝ} (F : Fam3S Q M Rad) (S : StatesA k p C L D J₀ J₁ D₀ D₁ V W X) (hP : ∀ z ∈ V, PathIn J₀ D₀ (W z.1) z.2)
    (hB : Based p L A J₀ J₁) (ht : Tied p L J₀ J₁ C D D₀ D₁) : ∃ q : MidDataA,
      MidHoldsOn (liveS C p k L D) q C p k L D J₀ J₁ D₀ D₁ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, TwinsB k p C L D J₀ J₁ D₀ D₁ (Q.H + Rad ε + 1) R → MidNearA q C p L D J₀ D₀ R ε := by
  have hv : (box₀ J₀).box.valid := (N11_4Rdj.box_ok hB.ends.ok₀).1
  have ms := meas_sig hv D₀ D₁
  obtain ⟨K, _, hK⟩ := S.law
  obtain ⟨K₀, _, hK₀⟩ := cutKer K ms Q.mKp Q.mRd
  have okx := okS S
  have tr : ∀ z ∈ V, trim J₀ J₁ .redraw (mcd J₀ D₀ D₁ (W z.1) z.2 (X z)) = sig J₀ D₀ D₁ z := fun z hz => S.trim hB ht hz
  obtain ⟨g, G, mg, aG, bG, dG, fG, cG⟩ := F (Rec × Curve) V (fun z => Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))) S.ana
    (fun z hz => Q.valid _ (okx z hz)) (family Q S hB ht hv) K₀ (Q.R.comap (sig J₀ D₀ D₁) ms)
    (fun z hz => by rw [Q.law₀ _ (okx z hz), tr z hz, hK₀ z, ← hK z hz]; rfl)
    (fun z hz => by rw [Q.law₁ _ (okx z hz), tr z hz, Kernel.comap_apply])
  -- the record of an arc, and the reference
  let rc : (Rec × Curve) × Curve → (Rec × Curve) × Curve := fun y => (y.1, Q.rd (sig J₀ D₀ D₁ y.1, y.2))
  have mrc : Measurable rc := measurable_fst.prodMk (Q.mRd.comp ((ms.comp measurable_fst).prodMk measurable_snd))
  have mpb : Measurable fun y : (Rec × Curve) × Curve => Q.phys (sig J₀ D₀ D₁ y.1, (rc y).2) :=
    Q.mPhys.comp ((ms.comp measurable_fst).prodMk (measurable_snd.comp mrc))
  obtain ⟨Rf, _, hRf⟩ := cutKer (Q.R.comap (tau D₀ D₁) (meas_tau D₀ D₁)) (meas_tau D₀ D₁) MeasurableSet.univ Q.mPhys
  have hRf' : ∀ z : Rec × Curve, Rf (z.1.1, (box₀ J₀).box.crossing z.2) = (Q.R (sig J₀ D₀ D₁ z)).map fun e => Q.phys (sig J₀ D₀ D₁ z, e) :=
    fun z => by
      rw [hRf]
      simp only [mem_univ, ofPred_true, Measure.restrict_univ, Kernel.comap_apply]
      rfl
  let q : MidDataA :=
    { R := Rf
      g := fun y => -g (rc y)
      G := (rc ⁻¹' G ∩ {y | Q.phys (sig J₀ D₀ D₁ y.1, (rc y).2) = y.2}) ∩
        {y | y.1 ∈ V ∧ (mcd J₀ D₀ D₁ (W y.1.1) y.1.2 (X y.1)).Arc J₀ J₁ .redraw y.2}
      fin := inferInstance
      meas := (mg.comp mrc).neg
      ana := ((aG.preimage mrc).inter (measurableSet_eq_fun mpb measurable_snd).ana).inter S.arc }
  -- one state
  have arcs : ∀ z ∈ V, Ana {m | (mcd J₀ D₀ D₁ (W z.1) z.2 (X z)).Arc J₀ J₁ .redraw m} := fun z hz => by
    have := S.arc.preimage (measurable_prodMk_left (x := z))
    refine (congrArg Ana (Set.ext fun m => ?_)).mp this
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  have one : ∀ z ∈ V, (∀ᵐ e ∂(Q.R (sig J₀ D₀ D₁ z)), (z, Q.phys (sig J₀ D₀ D₁ z, e)) ∈ q.G ∧
      Q.rd (sig J₀ D₀ D₁ z, Q.phys (sig J₀ D₀ D₁ z, e)) = e) := fun z hz => by
    have h1 := rec_ae Q (okx z hz) hk (arcs z hz)
    have h2 := fG z hz
    have ac : Q.R (sig J₀ D₀ D₁ z) ≪ (Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))).law k false := by
      have := (dG z hz).2.1.1
      rwa [Q.law₁ _ (okx z hz), tr z hz] at this
    refine ac.ae_le ?_
    filter_upwards [h1, h2] with e h3 h4
    rw [tr z hz] at h3
    refine ⟨⟨⟨?_, ?_⟩, hz, h3.1⟩, h3.2⟩
    · show (z, Q.rd (sig J₀ D₀ D₁ z, Q.phys (sig J₀ D₀ D₁ z, e))) ∈ G
      rw [h3.2]; exact h4
    · show Q.phys (sig J₀ D₀ D₁ z, Q.rd (sig J₀ D₀ D₁ z, Q.phys (sig J₀ D₀ D₁ z, e))) = _
      rw [h3.2]
  have mph : ∀ z, Measurable fun e => Q.phys (sig J₀ D₀ D₁ z, e) := fun z => Q.mPhys.comp measurable_prodMk_left
  have mrd : ∀ z, Measurable fun e => Q.rd (sig J₀ D₀ D₁ z, e) := fun z => Q.mRd.comp measurable_prodMk_left
  have law : ∀ z ∈ V, (((X z).law k).restrict {c | ∃ m, (mcd J₀ D₀ D₁ (W z.1) z.2 (X z)).Arc J₀ J₁ .redraw m ∧ m.Prefix c}).map (arm J₁ D₁) =
      weight (Rf (z.1.1, (box₀ J₀).box.crossing z.2)) fun m => Real.exp (-g (rc (z, m))) :=
    fun z hz => by
      have ok := okx z hz
      have T := tr z hz
      have e1 := mid_map Q ok hB.ends (D₁ := D₁) rfl
      have dd := dG z hz
      rw [T] at e1
      rw [Q.law₁ _ ok, T] at dd
      rw [hRf' z]
      exact e1.trans (flip_map (g := fun e => g (z, e)) (r := fun m => Q.rd (sig J₀ D₀ D₁ z, m)) (mph z) (mrd z) dd
        ((one z hz).mono fun e he => he.2))
  have full : ∀ z ∈ V, ∀ᵐ m ∂(Rf (z.1.1, (box₀ J₀).box.crossing z.2)), (z, m) ∈ q.G := fun z hz => by
    rw [hRf' z]
    exact ae_map_ana (mph z) (q.ana.preimage (measurable_prodMk_left (x := z))) ((one z hz).mono fun e he => he.1)
  refine ⟨q, ⟨fun y hy => ?_, fun w hw => ?_, fun w hw => ?_⟩, fun ε hε R hR => ?_⟩
  · show |-g (rc y)| ≤ M
    rw [abs_neg]
    exact (bG _ hy.1.1).2.1
  · obtain ⟨hW, hV⟩ := S.full w hw
    refine hV.mono fun u hu => ?_
    obtain ⟨hu, h1, h2, h3⟩ := hu
    have := law _ hu
    rw [show W (recEnds C p L D w, u).1 = w from hW, h3, show {c | ∃ m, (mcd J₀ D₀ D₁ w u (X (recEnds C p L D w, u))).Arc J₀ J₁ .redraw m ∧
      m.Prefix c} = {c | ∃ m, (mch k p J₀ D₀ D₁ w u).Arc J₀ J₁ .redraw m ∧ m.Prefix c} from
        Set.ext fun c => exists_congr fun m => and_congr_left fun _ => arc_same h1 h2] at this
    exact this
  · exact (S.full w hw).2.mono fun u hu => full _ hu.1
  · intro S₁ S₂ b u m m' h₁ h₂ hm
    show |-g (rc _) - -g (rc _)| ≤ ε
    rw [neg_sub_neg, abs_sub_comm]
    exact cG ε hε _ h₁.1.1 _ h₂.1.1 fun t => twins_twin Q S hP hB ht hR h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 hm (bG _ h₁.1.1).2.2 (bG _ h₂.1.1).2.2
      h₁.1.2 h₂.1.2 t

/-- **The middle of the redrawn chord from its parts.** -/
theorem midPartS_of {Adm : Profile → ℝ → Scheme → Prop} (hk : ordinary k) (hp : p.valid) (hM : MiddleTrimAtS .redraw) (h₁ : NearOrd)
    (h₂ : FacFull) (h₃ : OkPartB k p Adm) (h₄ : TwinPartB k p Adm) : MidPartS Adm k p := by
  filter_upwards [h₃, h₄] with L g₃ g₄ A hA J₀ J₁ hB
  obtain ⟨Q⟩ := exists_mid3S hM hk hp hB.ends
  obtain ⟨m₃, g₃⟩ := g₃ A hA J₀ J₁ hB
  obtain ⟨m₄, g₄⟩ := g₄ A hA J₀ J₁ hB
  obtain ⟨M, Rad, hM0, -, F⟩ := famStep h₁ h₂ hk Q.hδ Q.hB 3 Q.N
  have key : ∀ (C : Copy A) (D : ℝ), ∃ q : MidDataA, ∀ D₀ D₁, max m₃ m₄ ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      MidHoldsOn (liveS C p k L D) q C p k L D J₀ J₁ D₀ D₁ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, TwinsB k p C L D J₀ J₁ D₀ D₁ (Q.H + Rad ε + 1) R → MidNearA q C p L D J₀ D₀ R ε := by
    intro C D
    by_cases h : max m₃ m₄ ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    · obtain ⟨hD, D₀, D₁, ht⟩ := h
      obtain ⟨V, W, X, S, hP⟩ := g₃ C D D₀ D₁ ((le_max_left _ _).trans hD) ht
      obtain ⟨q, hq⟩ := mid_one hk Q F S hP hB ht
      refine ⟨q, fun D₀' D₁' _ ht' => ?_⟩
      obtain rfl := ht.unique ht'
      have e : D₁ = D₁' := by
        have : N11_4ProtectedStroke.h₁ J₁ D₁ = N11_4ProtectedStroke.h₁ J₁ D₁' := ht.hgt₁.symm.trans ht'.hgt₁
        unfold N11_4ProtectedStroke.h₁ at this
        linarith
      subst e
      exact hq
    · exact ⟨⟨0, fun _ => 0, ∅, inferInstance, measurable_const, MeasurableSet.empty.ana⟩, fun D₀ D₁ hD ht => (h ⟨hD, D₀, D₁, ht⟩).elim⟩
  choose q hq using key
  refine ⟨M, max m₃ m₄, q, hM0, fun C D D₀ D₁ hD ht => (hq C D D₀ D₁ hD ht).1, fun ε hε => ?_⟩
  filter_upwards [g₄ (Q.H + Rad ε + 1)] with R hR C D D₀ D₁ hD ht hc
  exact (hq C D D₀ D₁ hD ht).2 ε hε R (hR C D D₀ D₁ ((le_max_right _ _).trans hD) ht hc)

end IGBlueprint.Lib.N11_4Rtm
