Generated componentwise identities for the complex (`Cx`) files of `TDLean/Constructive`.

    python3 scripts/cxgen/gen_rules.py scripts/cxgen/CxRules.tmpl TDLean/Constructive/CxRules.lean
    python3 scripts/cxgen/gen_trig.py  scripts/cxgen/CxTrig.tmpl  TDLean/Constructive/CxTrig.lean

Each `@@NAME@@` in a template is replaced by a `⟨RE.eqv … (re), RE.eqv … (im)⟩` term built by
`scripts/cxgen.py`. The generated `.lean` files are the source of truth and are committed.
