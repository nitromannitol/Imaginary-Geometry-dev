:= by
  obtain ⟨N, hN, hends, hsec, hexh⟩ := IGBlueprint.Lib.N78_2Trim.exists_trim I s (I.receive_relOpen hI s) Z hZ
    hR.1.1 hR.2.1.2.1 hm hsub
  refine ⟨N, fun n => ?_, ?_⟩
  · obtain ⟨hv, hio, hinner, houter, hchart, hentry, hexit, hmodel, hfl, htrim⟩ := hN n
    refine ⟨hv, ⟨?_, ?_, ?_⟩, houter.le, hmodel, htrim⟩
    · obtain ⟨hopen, hev, hchord⟩ := hR.1
      refine ⟨hio, ?_, ?_⟩
      · rw [hchart]
        exact hends n hev
      · rw [hchart, hmodel]
        exact hchord
    · obtain ⟨-, hflR, ε, hε, h0, h1⟩ := hR.2.1
      obtain ⟨δ, hδ, h0', h1'⟩ := hsec n _ ε hε h0 h1
      refine ⟨hio, hfl.trans hflR, δ, hδ, ?_, ?_⟩
      · rw [hentry, hmodel]
        exact h0'
      · rw [hexit, hmodel]
        exact h1'
    · intro u hu h
      rw [hchart] at h ⊢
      rw [houter]
      exact hR.2.2 u hu (hfl h)
  · ext A
    rw [mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := hexh A h1 h2 h3
      obtain ⟨-, -, -, -, -, hentry, -⟩ := hN n
      exact ⟨n, h1.trans hentry.symm, hn, h3⟩
    · rintro ⟨n, h1, h2, h3⟩
      obtain ⟨-, -, hinner, -, -, hentry, -, -, hfl, -⟩ := hN n
      exact ⟨h1.trans hentry, h2.trans (union_subset_union hinner hfl), h3⟩
