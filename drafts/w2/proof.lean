  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h0, h1, b, c, h01, Pb, Pc, le, P, he, tB, tC, st, hF⟩ :=
    setup I hI hs A X s h D hD e
  have B := Pb.bank hm
  have C := Pc.bank hm
  have mk : D.marked := hD.2.1
  have ch : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec mk
  have k := chart_of ch
  have far : I.oneEdge = pt '' {z : ℂ | z.re = I.modulus} := rfl
  have ent : D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := hD.2.2.2.1
  rw [tB, tC] at ent
  obtain ⟨⟨_, ⟨sq, sqI, rfl⟩, esq⟩, ⟨_, ⟨tq, tqI, rfl⟩, etq⟩⟩ := ent
  -- the entrance is not on the far edge
  have enf : D.enter ∉ pt '' {z : ℂ | z.re = I.modulus} := by
    rintro ⟨z, hz, ez⟩
    have z1 : z = b sq := OnePoint.coe_injective (ez.trans esq.symm)
    have z2 : z = c tq := OnePoint.coe_injective (ez.trans etq.symm)
    have s1 : sq = 1 := Pb.far sq sqI (z1 ▸ hz)
    have t1 : tq = 1 := Pc.far tq tqI (z2 ▸ hz)
    have := congrArg Complex.im (z1.symm.trans z2)
    rw [s1, t1, Pb.top, Pc.top] at this
    exact h01.ne this
  have meet : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, b s' = c t' →
      IGBlueprint.Piece.N77_4.extPath b s' = IGBlueprint.Piece.N77_4.extPath c t' := by
    intro s' hs' t' ht' h'
    rw [IGBlueprint.Piece.N77_4.extPath_mid b hs', IGBlueprint.Piece.N77_4.extPath_mid c ht', h']
  have qcl : pt (IGBlueprint.Piece.N77_4.extPath b sq) ∈ closure D.U := by
    rw [IGBlueprint.Piece.N77_4.extPath_mid b sqI, esq]
    exact he
  have bq : b sq = c tq := OnePoint.coe_injective (esq.trans etq.symm)
  have leave : D.leave ∈ I.oneEdge := by
    rcases hD.2.2.2.2 with h' | ⟨mem, order⟩
    · exact h'
    exfalso
    replace mem : D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := mem
    rw [tB, tC] at mem
    obtain ⟨⟨_, ⟨sp, spI, rfl⟩, esp⟩, ⟨_, ⟨tp, tpI, rfl⟩, etp⟩⟩ := mem
    have bp : b sp = c tp := OnePoint.coe_injective (esp.trans etp.symm)
    have lt : sq < sp := by
      refine order_of_times (B := (I.pieces A s).1) (g := fun t => pt (b t))
        (OnePoint.continuous_coe.comp_continuousOn Pb.cont)
        (fun x hx y hy h' => Pb.inj hx hy (OnePoint.coe_injective h'))
        (by rw [tB, image_image]) (by rw [st, Pb.zero]) sqI spI ?_
      show (I.pieces A s).1.firstTime {pt (b sq)} < (I.pieces A s).1.firstTime {pt (b sp)}
      rw [esq, esp]
      exact order
    exact P.no_later hm h01 B C le (meet sq sqI tq tqI bq) (meet sp spI tp tpI bp) lt qcl
  refine ⟨leave, ?_, ?_, pole_not_closure P hm h01 B C⟩
  · intro x t hx ht
    exact ray_closed k P hm h01 B C enf (far ▸ leave) hx ht
  · intro hs0 henter σ
    obtain ⟨Fd, hA⟩ := hF hs0
    subst hs0
    have ee : D.enter = pt ((F : ℂ) * Complex.I) := by rw [henter, Fd]; rfl
    have no : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, b s' = c t' → s' = 0 ∧ t' = 0 := by
      intro s' hs' t' ht' h'
      have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have b0 : b 0 = c 0 := by rw [Pb.zero, Pc.zero]
      have s0 : s' = 0 := by
        by_contra ne
        have pos : 0 < s' := lt_of_le_of_ne hs'.1 (Ne.symm ne)
        refine P.no_later hm h01 B C le (meet 0 z 0 z b0) (meet s' hs' t' ht' h') pos ?_
        convert he using 1
        rw [IGBlueprint.Piece.N77_4.extPath_mid b z, Pb.zero, ee]
      refine ⟨s0, Pc.inj ht' z ?_⟩
      rw [← h', s0, b0]
    have sides := sides_of k P hm h01 Pb Pc ee (far ▸ leave) no
    have re0 : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
    cases σ
    · have mem : pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ (I.pieces A false).2.trace := by
        have e2 : (I.pieces A false).2 = ((linePiece I.driver (I.nearestBase A .left)).map
            (atInfinity (fun z => z * Complex.I))).join
            (A.between (pt ((I.nearestBase A .left : ℂ) * Complex.I)) A.finish) := rfl
        rw [e2, IGBlueprint.Piece.N78_LastChamber.trace_leg _ _ _
          (between_start (near_left hs hA))]
        exact Or.inl ⟨_, ⟨_, right_mem_uIcc, rfl⟩, rfl⟩
      rw [tC] at mem
      obtain ⟨_, ⟨t, ht, rfl⟩, et⟩ := mem
      have ct := OnePoint.coe_injective et
      obtain ⟨x, hx, ex⟩ := sides.2 t ht (by rw [ct]; exact re0 _)
      refine ⟨x, ?_, ex.trans et⟩
      show 0 ≤ (-1 : ℝ) * x
      linarith
    · have mem : pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ (I.pieces A false).1.trace := by
        have e1 : (I.pieces A false).1 = ((linePiece I.driver (I.nearestBase A .right)).map
            (atInfinity (fun z => z * Complex.I))).join
            ((A.map (atInfinity (deck (-1)))).between
              (pt ((I.nearestBase A .right : ℂ) * Complex.I))
              (A.map (atInfinity (deck (-1)))).finish) := rfl
        rw [e1, IGBlueprint.Piece.N78_LastChamber.trace_leg _ _ _
          (between_start (near_right hs hA))]
        exact Or.inl ⟨_, ⟨_, right_mem_uIcc, rfl⟩, rfl⟩
      rw [tB] at mem
      obtain ⟨_, ⟨t, ht, rfl⟩, et⟩ := mem
      have bt := OnePoint.coe_injective et
      obtain ⟨x, hx, ex⟩ := sides.1 t ht (by rw [bt]; exact re0 _)
      refine ⟨x, ?_, ex.trans et⟩
      show 0 ≤ (1 : ℝ) * x
      linarith
