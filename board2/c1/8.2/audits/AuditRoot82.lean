import IGBlueprint.S07
import IGBlueprint.S08
import IGBlueprint.Lib.N8_2Root
import IGBlueprint.Lib.N8_2Down

-- C1 audit for the proposed n8_2 body (no frozen edit). The open premises are explicit hypotheses.
open IGBlueprint

/-- N73 is exactly the frozen n7_3, quantified. -/
example : Lib.N8_2Half.N73 := fun k s u hk hu => n7_3 k s u hk hu

/-- The proposed S08 body of n8_2, against the frozen statement (Wall.shieldLimit by defeq). -/
theorem n8_2_body_check
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hcore : ∀ k, ordinary k → Lib.N8_2Root.NearTop k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  Lib.N8_2Root.n8_2_of_core (fun k s u hk hu => n7_3 k s u hk hu) k hk (hmeas k hk)
    (Lib.N8_2Root.topCore_of_near (fun k s u hk hu => n7_3 k s u hk hu) hk (hcore k hk))
    M hm u hu h b hc hb

/-- The same body with NearTop from the downward conditional laws and matched end data. -/
theorem n8_2_body_check_down
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hdown : ∀ k, ordinary k → ∀ u : Wall, u.valid → Lib.N8_2Down.DownGiven k u)
    (hrec : ∀ k, ordinary k → Lib.N8_2Down.RecordNear k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check hmeas
    (fun k hk => Lib.N8_2Down.nearTop_of_records (hmeas k hk) (hdown k hk) (hrec k hk))
    k hk M hm u hu h b hc hb

/-- The same body with DownGiven from 7.3 and joint measurability of the downward reading. -/
theorem n8_2_body_check_meas
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hread : ∀ k, ordinary k →
      Measurable fun z : Lib.N8_2Down.UpData × HField => Lib.N8_2Down.downRead k z.1 z.2)
    (hrec : ∀ k, ordinary k → Lib.N8_2Down.RecordNear k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check_down hmeas
    (fun k hk _ hu' => Lib.N8_2Down.downGiven_of_measurable (fun k s u hk hu => n7_3 k s u hk hu)
      hk hu' (hread k hk))
    hrec k hk M hm u hu h b hc hb

#print axioms n8_2_body_check
#print axioms n8_2_body_check_meas
#print axioms n8_2_body_check_down
#print axioms Lib.N8_2Down.nearTop_of_records
#print axioms Lib.N8_2Down.downArc_eq
#print axioms Lib.N8_2Root.n8_2_of_core
#print axioms Lib.N8_2Root.topCore_of_near
#print axioms Lib.N8_2Root.pocketTop
