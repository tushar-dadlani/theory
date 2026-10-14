# Standalone build. Does not use the root td-theory Makefile: this development
# must compile on its own, independent of the files in the main tree that do not
# build.

ROCQ  ?= coqc
FLAGS := -Q . ProteinSpectral

VFILES := AminoAcid.v Spectral.v Gershgorin.v
VOFILES := $(VFILES:.v=.vo)

.PHONY: all audit clean

all: $(VOFILES)

AminoAcid.vo: AminoAcid.v
	$(ROCQ) $(FLAGS) $<

Spectral.vo: Spectral.v AminoAcid.vo
	$(ROCQ) $(FLAGS) $<

Gershgorin.vo: Gershgorin.v
	$(ROCQ) $(FLAGS) $<

# Mechanically check the assumption split documented in Audit.v:
#   14 results closed under the global context,
#    3 (the R-based Gershgorin results) depending on exactly the two Stdlib
#      real-number axioms and nothing else.
audit: $(VOFILES)
	@$(ROCQ) $(FLAGS) Audit.v > audit.out 2>&1 || (cat audit.out; exit 1)
	@closed=$$(grep -c '^Closed under the global context$$' audit.out); \
	 sig=$$(grep -c 'sig_forall_dec' audit.out); \
	 fext=$$(grep -c 'functional_extensionality_dep' audit.out); \
	 other=$$(grep -c 'Admitted\|admit' audit.out); \
	 echo "closed=$$closed sig_forall_dec=$$sig funext=$$fext admitted=$$other"; \
	 if [ "$$closed" -eq 14 ] && [ "$$sig" -eq 3 ] && [ "$$fext" -eq 3 ] \
	    && [ "$$other" -eq 0 ]; then \
	   echo "AUDIT PASS"; \
	 else \
	   echo "AUDIT FAIL — assumption profile changed; see audit.out"; exit 1; \
	 fi

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux audit.out
