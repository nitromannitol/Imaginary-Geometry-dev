/-- `deformation_stubs` from the strip chart, the ribbons of the strip, and the two statements about ribbon pairs. -/
theorem deformation_stubs_of (hchart : type_of% @StubStrip.exists_stripChart) (hrib : type_of% @stub_ribbons)
    (hnear : type_of% @near_first_stubs) (hcross : type_of% @cross_first_stubs)
    (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) :
    ∃ level : Curve → Curve → ℕ,
    (∀ X Y, keepsStubs A D j (X,Y) → 0 < level X Y →
      ∃ X', keepsStubs A D j (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → keepsStubs A D j (X'',Y) →
        ∃ Y', keepsStubs A D j (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → keepsStubs A D j (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ S : Set (Ribbon × Ribbon), S.Countable ∧ (∀ k ∈ S, ribbonPair k.1 k.2 A D j) ∧
      ∀ X Y, keepsStubs A D j (X,Y) → level X Y = 0 →
        ∃ k ∈ S, k.1.confined (X.between k.1.entry k.1.exit) ∧ keepsStubs A D j (X, secondModel A D j k.2) := by
  classical
  refine ⟨IGBlueprint.Lib.N77_4S.level A D j, IGBlueprint.Lib.N77_4S.drop A D j hdis, ?_⟩
  have near := fun k : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} => hnear A D j hdis k.1.1 k.1.2 k.2
  choose ε ε0 H using near
  set U : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} → Set Curve :=
    fun k => Metric.ball ((A.join k.1.1.model).join D) (ε k) with hU
  obtain ⟨T, Tc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => Metric.isOpen_ball)
  refine ⟨Subtype.val '' T, Tc.image _, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact k.2
  intro X Y hXY h0
  have hk : IGBlueprint.Lib.N77_4S.keeps A D j (X, Y) := hXY
  obtain ⟨rr, -⟩ := IGBlueprint.Lib.N77_4S.real_of_keeps (A := A) (D := D) (j := j) hdis hk
  obtain ⟨u, v, p, q, R, el⟩ := IGBlueprint.Lib.N77_4S.level_real (A := A) (D := D) (j := j) hdis hk
  have hn : IGBlueprint.Lib.N77_4.Nice u p q := by
    by_contra c
    rw [h0, IGBlueprint.Lib.N77_4.lvl, if_neg c] at el
    omega
  obtain ⟨β, γ, E, F, sβ, sγ, iβ, iγ, hd, β0, β1, γ0, γ1, hE, hF, hX, hk'⟩ :=
    IGBlueprint.Lib.N77_4S.split_nice (A := A) (D := D) (j := j) hdis rr R hn
  obtain ⟨hA, hA', hD, hD'⟩ := keeps_ends hXY
  obtain ⟨m, φ, hφ⟩ := hchart A D hdis hA hA' hD hD'
  obtain ⟨B, C, hp, mB, -⟩ := hrib A D j hdis m φ hφ β γ E F sβ sγ iβ iγ hd β0 β1 γ0 γ1 hE hF hk'
  have eX : (A.join B.model).join D = X := by rw [mB]; exact hX
  have mem : X ∈ ⋃ k, U k := by
    refine mem_iUnion.2 ⟨⟨(B, C), hp⟩, ?_⟩
    show dist X ((A.join B.model).join D) < ε ⟨(B, C), hp⟩
    rw [eX, dist_self]
    exact ε0 _
  rw [← hT] at mem
  obtain ⟨k, hkT, hkX⟩ := mem_iUnion₂.1 mem
  have conf : k.1.1.confined (X.between k.1.1.entry k.1.1.exit) := by
    refine H k X Y hXY ?_
    rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd, dist_comm]
    exact hkX
  exact ⟨k.1, ⟨k, hkT, rfl⟩, conf, hcross A D j hdis k.1.1 k.1.2 k.2 X Y conf hXY⟩

/-- The statement of `deformation_stubs`, word for word. -/
theorem deformation_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) :
    ∃ level : Curve → Curve → ℕ,
    (∀ X Y, keepsStubs A D j (X,Y) → 0 < level X Y →
      ∃ X', keepsStubs A D j (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → keepsStubs A D j (X'',Y) →
        ∃ Y', keepsStubs A D j (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → keepsStubs A D j (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ S : Set (Ribbon × Ribbon), S.Countable ∧ (∀ k ∈ S, ribbonPair k.1 k.2 A D j) ∧
      ∀ X Y, keepsStubs A D j (X,Y) → level X Y = 0 →
        ∃ k ∈ S, k.1.confined (X.between k.1.entry k.1.exit) ∧ keepsStubs A D j (X, secondModel A D j k.2) :=
  deformation_stubs_of (@StubStrip.exists_stripChart) (@stub_ribbons) (@near_first_stubs) (@cross_first_stubs)
    A D j hdis

#print axioms deformation_stubs_of
#print axioms deformation_stubs
