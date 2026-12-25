import MoTWeld.BeadSum
import MoT.S16C4D

/-!
# The cut cone after the addition of a continuous function

`addCut`: the components of the list `d` with their charts, read with the field `h + u`. Its beads are those of `d` with the additions `u ∘ F`, which
are bounded because a bead has a compact closure in `ℂ ∖ {0}`. All statements are deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PlaneShores

open MoT.Anc MoT.S16C3B

variable {γ : ℝ} {h : PlaneField} {c : Curve} {d : CutData} {u : ℂ → ℝ}

/-- The same pieces with the field `h`. -/
def addCut (γ : ℝ) (h : PlaneField) (d : CutData) : CutData :=
  ⟨d.idx, d.piece, fun m => (d.out m).map fun x => (x.1, chg γ hWin (localCoord (d.piece m).F) h)⟩

theorem addCut_some (γ : ℝ) (h : PlaneField) (d : CutData) (m : ℕ) : ((addCut γ h d).out m).isSome ↔ (d.out m).isSome := by
  simp [addCut]

theorem addCut_lab (γ : ℝ) (h : PlaneField) (d : CutData) (m : ℕ) : lab (addCut γ h d).out m = lab d.out m := by
  simp only [lab, addCut, Option.map_map]; rfl

theorem addCut_field (γ : ℝ) (h : PlaneField) {d : CutData} {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt (addCut γ h d).out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
  simp [fieldAt, addCut, hx]

theorem lab_single {X : Type} (x y : X) (i : ℕ) : lab (RawChain.single x) i = lab (RawChain.single y) i := by
  unfold lab RawChain.single; split_ifs <;> rfl

theorem addCut_isCut (hd : IsSlitCut γ (h, fun _ => c) d) (h' : PlaneField) : IsSlitCut γ (h', fun _ => c) (addCut γ h' d) := by
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' => hd.2.1 m m' ((addCut_some γ h' d m).1 hm) ((addCut_some γ h' d m').1 hm'),
    fun i l g c' hr p hp => ?_, fun m m' hm hm' => ?_⟩
  · have hm : (d.out m).isSome := (addCut_some γ h' d m).1 (by rw [hg]; rfl)
    obtain ⟨hp, h0⟩ := Sk16.piece_of hd hm
    refine ⟨0, h', fun _ => c, ?_, hp, ?_⟩
    · show RawChain.single _ (d.idx m) = _
      rw [h0]; rfl
    · exact (S16C3B.fieldAt_eq hg).symm.trans (addCut_field γ h' hm)
  · obtain ⟨hi, e⟩ := S13C0.single_eq hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨m, h1, h2, h3⟩ := hd.2.2.1 0 0 h (fun _ => c) rfl p hp
    exact ⟨m, (addCut_some γ _ d m).2 h1, h2.trans hi.symm, h3⟩
  · rw [addCut_lab, addCut_lab]
    refine (hd.2.2.2 m m' ((addCut_some γ h' d m).1 hm) ((addCut_some γ h' d m').1 hm')).trans ?_
    rw [lab_single (h, fun _ : Fin 1 => c) (h', fun _ : Fin 1 => c), lab_single (h, fun _ : Fin 1 => c) (h', fun _ : Fin 1 => c)]
    rfl

/-- The closure of a bead is compact in `ℂ ∖ {0}`, so a function which is continuous there is bounded on the bead. -/
theorem bead_bounded (hd : IsSlitCut γ (h, fun _ => c) d) (hg : Sk16.SlitGeometry c d)
    (hends : ∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) (hu : ContinuousOn u {0}ᶜ) {m : ℕ}
    (hm : (d.out m).isSome) : ∃ C, ∀ z ∈ points hWin, |u (localCoord (d.piece m).F z)| ≤ C := by
  have hE := Sk16.piece_ext hd hm
  obtain ⟨g1, g2, g3⟩ := chart_good (q := (h, fun _ => c)) hd hg hm
  have hK : IsCompact ((d.piece m).F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hE.2
  obtain ⟨-, h0, h1⟩ := ((Sk16.piece_of hd hm).1.2 .right).1
  have hab := ((Sk16.piece_of hd hm).1.2 .right).2.2.1
  obtain ⟨ha, hb⟩ := hends m hm .right
  have ne : ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ pt 0 ∧ c.run t ≠ pole := fun t ht =>
    ⟨fun e => ht.1.ne' ((hg.ends t (Ioo_subset_Icc_self ht)).1.1 e), fun e => ht.2.ne ((hg.ends t (Ioo_subset_Icc_self ht)).2.1 e)⟩
  -- the three kinds of points of the closed half-plane
  have hv : ∀ z ∈ closure half, (d.piece m).F z ≠ pt 0 ∧ (d.piece m).F z ≠ pole := by
    intro z hz
    induction z using OnePoint.rec with
    | infty =>
      have e : (d.piece m).F pole = c.run ((d.piece m).b .right) := h1
      show (d.piece m).F pole ≠ _ ∧ (d.piece m).F pole ≠ _
      rw [e]; exact ne _ ⟨ha.trans hab, hb⟩
    | coe w =>
      show (d.piece m).F (pt w) ≠ _ ∧ (d.piece m).F (pt w) ≠ _
      by_cases hw : w = 0
      · have e : (d.piece m).F (pt 0) = c.run ((d.piece m).a .right) := h0
        rw [hw, e]; exact ne _ ⟨ha, hab.trans hb⟩
      · have him : 0 ≤ w.im := by
          by_contra hn
          have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
          obtain ⟨_, ⟨a, ha', rfl⟩, b, hb', e⟩ := mem_closure_iff.1 hz _ ho ⟨w, not_le.1 hn, rfl⟩
          have e' : b = a := OnePoint.coe_injective e
          rw [e'] at hb'
          exact lt_asymm (show a.im < 0 from ha') (show 0 < a.im from hb')
        have hne := g2 w ⟨him, hw⟩
        refine ⟨fun e => hne ?_, fun e => hne ?_⟩
        · show value ((d.piece m).F (pt w)) = 0
          rw [e]; rfl
        · show value ((d.piece m).F (pt w)) = 0
          rw [e]; rfl
  have hval : ContinuousOn value ((d.piece m).F '' closure half) :=
    S08S1.continuousOn_value (by rintro ⟨z, hz, e⟩; exact (hv z hz).2 e)
  have hK' : IsCompact (value '' ((d.piece m).F '' closure half)) := hK.image_of_continuousOn hval
  have hsub : value '' ((d.piece m).F '' closure half) ⊆ ({0}ᶜ : Set ℂ) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact value_ne (hv z hz).1 (hv z hz).2
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (hu.mono hsub)
  exact ⟨C, fun z hz => hC _ ⟨_, ⟨pt z, subset_closure ⟨z, hz, rfl⟩, rfl⟩, rfl⟩⟩

/-- The field of an entry after the addition. -/
theorem field_add (hd : IsSlitCut γ (h, fun _ => c) d) (hg : Sk16.SlitGeometry c d) (hu : ContinuousOn u {0}ᶜ)
    (hli : LocallyIntegrable u volume) {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt (addCut γ (h + regular ⊤ u) d).out m = fieldAt d.out m + regular hWin fun z => u (localCoord (d.piece m).F z) := by
  obtain ⟨g1, g2, -⟩ := chart_good (q := (h, fun _ => c)) hd hg hm
  have hpU : pole ∉ (d.piece m).U := fun h' =>
    Lib.SphereTopology.isComp_subset (Sk16.piece_comp (q := (h, fun _ => c)) hd hg hm) h' (Sk16.pole_mem_trace (q := (h, fun _ => c)) hg)
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin ((Sk16.piece_of hd hm).1.2 .left).1 hpU
  have hf : Conf (localCoord (d.piece m).F) hWin ⊤ := ⟨d1, b1.injOn, fun _ _ => trivial⟩
  rw [addCut_field γ _ hm, field_of hd hm]
  exact chg_add hf h (hli.locallyIntegrableOn _) ((hu.comp g1 g2).mono (subset_union_left.trans edge_sub))

/-- The conclusion for one sample: a cut with equal shores, no length on multiple points, and all readings of the beads. -/
def Concl (γ : ℝ) (c : Curve) (h : PlaneField) : Prop := S13C0.OnceDense c ∧ c.start = pt 0 ∧ c.finish = pole ∧
  ∃ d : CutData, IsSlitCut γ (h, fun _ => c) d ∧ Sk16.SlitGeometry c d ∧
    (∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) ∧ {m | (d.out m).isSome}.Infinite ∧
    shoreLen γ d .left = shoreLen γ d .right ∧ (∀ s, shoreLen γ d s (multipleTimes c) = 0) ∧
    ∀ m, (d.out m).isSome → let k := chg γ quantumStrip Complex.exp (fieldAt d.out m)
      (AreaLimit γ k (areaLimit γ k) ∧ areaLimit γ k univ ∈ Ioo 0 ⊤) ∧
      ∀ s, StripLengthLimit γ (stripShore k s) (stripLengthLimit γ (stripShore k s)) ∧
        (stripLengthLimit γ (stripShore k s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ (fieldAt d.out m) s

/-- What is used of the curve alone. -/
structure Crv (γ : ℝ) (c : Curve) : Prop where
  once : S13C0.OnceDense c
  geo : ∀ (h : PlaneField) (d : CutData), IsSlitCut γ (h, fun _ => c) d → Sk16.SlitGeometry c d
  ends : ∀ (h : PlaneField) (d : CutData), IsSlitCut γ (h, fun _ => c) d →
    (∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) ∧ {m | (d.out m).isSome}.Infinite

/-- **One sample**: the conclusion passes from the field `h` to `h + u`. -/
theorem concl_add (hγ : γ ∈ Ioo (0 : ℝ) 2) (hc : Crv γ c) (hd : IsSlitCut γ (h, fun _ => c) d)
    (hR : ∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m)) (hs : shoreLen γ d .left = shoreLen γ d .right)
    (hn : ∀ s, shoreLen γ d s (multipleTimes c) = 0) (hu : ContinuousOn u {0}ᶜ) (hli : LocallyIntegrable u volume) :
    Concl γ c (h + regular ⊤ u) := by
  have hg := hc.geo h d hd
  have hd' := addCut_isCut hd (h + regular ⊤ u)
  have hg' := hc.geo _ _ hd'
  have hw := fun s => shore_weyl (q := (h, fun _ => c)) hγ hd hg (fun m hm => (hR m hm).good) hu hli hd' s
  refine ⟨hc.once, ?_, ?_, _, hd', hg', (hc.ends _ _ hd').1, (hc.ends _ _ hd').2, by rw [hw, hw, hs], fun s => ?_, fun m hm => ?_⟩
  · exact (hg.ends 0 unitInterval.zero_mem).1.2 rfl
  · exact (hg.ends 1 unitInterval.one_mem).2.2 rfl
  · rw [hw]; exact withDensity_absolutelyContinuous _ _ (hn s)
  · have hm' := (addCut_some γ _ d m).1 hm
    obtain ⟨g1, g2, -⟩ := chart_good (q := (h, fun _ => c)) hd hg hm'
    obtain ⟨C, hC⟩ := bead_bounded hd hg (hc.ends h d hd).1 hu hm'
    have H := (hR m hm').add hγ (u := fun z => u (localCoord (d.piece m).F z)) (hu.comp g1 g2) hC
    rw [← field_add hd hg hu hli hm'] at H
    exact H.concl

end MoT.Weld.PlaneShores
